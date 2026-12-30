import FinalRushExprIsolate
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

-- The entire init subtrace is determined by the ordered sequence of successful
-- offers followed by a single read of each cell in the source scan order.
def updates (M : Nat) : (Nat → Nat) → Calls → List (Bool × Nat × Nat)
  | _,[] => []
  | a,x::xs =>
    let i := initId M x.1
    (false,i,a i)::(true,i,min (a i) x.2)::updates M (putEntry M a x) xs

theorem exact_updates {j : Job I.tree W} {s t : Nat → Nat} {c : Code} {es : Log}
    (h : Replay (RearLog I j a M B) M H D s c es t) :
    es.filterMap cell=updates M s (commits c) := by
  induction h with
  | done => rfl
  | @note o a c es t h _ ih =>
    have no : cell o=none := by
      rcases h with ⟨l,hl,m⟩|g
      · exact quiet_iff.mp (quiet_rear hl) o m
      · cases g <;> rfl
    rw [List.filterMap_cons,no]
    exact ih
  | store _ _ _ _ ih =>
    simp only [List.filterMap_cons,cell,if_true]
    exact congrArg (List.cons _) (congrArg (List.cons _) ih)

theorem exact_sweep (M : Nat) (a : Nat → Nat) (xs : List EntryState) (n : Nat) :
    (TraceFinal.sweep M a xs n).1.filterMap cell=
      xs.map fun t => (false,initId M t,a (initId M t)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons t xs ih =>
    rw [TraceFinal.sweep]
    dsimp only
    split <;> simp [pre,cell,ih]

def traffic (j : Job T W) (a : ForwardTables) (d : StageData) :=
  let M := entryWidth j a
  let c := entryCode j a M d.2
  updates M startInit (commits c) ++
    (initStates M).map fun t => (false,initId M t,stateAt M c (initId M t))

theorem exact_cells {j : Job I.tree W} {d : StageData} (h : EntriesOK I j a d) :
    (entries j.adj W.robot W.holes a d.2).1.filterMap cell=traffic j a d := by
  obtain ⟨_,_,_,e,_,r,_⟩ := h
  rw [e]
  dsimp only
  rw [List.filterMap_append,List.filterMap_append,List.filterMap_append,exact_updates r,exact_sweep]
  simp [traffic,headOps,cell]

def EveryRound (b : Board I W) (es : Log) (v : Int) (out : String) :=
  ∀ f : W.holes W.robot=true, (line I W).all W.holes=false →
    ∃ ne : W.robot≠I.t,
    let j := b.job f ne
    let a := tab I W
    ∀ ds d tail, roundsUsed j=ds++d::tail →
      let M := entryWidth j a
      let c := entryCode j a M d.2
      let prefixLog := firstLog I W++setup I (line I W) W.holes++
        ds.flatMap (RushFrontSafe.stageOps j a)++[.tryRound d.1 d.2]
      let suffixLog := (segments j a d).flatMap (RushFrontSafe.front j a)++
        RushFrontSafe.leave j d++tail.flatMap (RushFrontSafe.stageOps j a)++[.output v out]
      EntriesOK I j a d ∧
      es=prefixLog++(entries j.adj W.robot W.holes a d.2).1++suffixLog ∧
      (entries j.adj W.robot W.holes a d.2).1.filterMap cell=traffic j a d ∧
      (∀ p q x, c=p++.store x::q →
        let i := initId M x.1
        let old := stateAt M p i
        Index i (6*M*M) ∧ Machine old ∧ Machine (min old x.2 : Nat) ∧
        ∃ rest, es=prefixLog++headOps j a M++(issue M p startInit).1++
          [.read "init" i old,.write "init" i (min old x.2)]++rest) ∧
      (∀ t∈segments j a d, Control I W t ∧
        RushFrontSafe.PartSafe a I.tree.vertices.length (a.count targets 1) (a.count holes 1) t ∧
        RushFrontSafe.LayerRun a I.tree.vertices.length (a.count targets 1) (a.count holes 1) t)

theorem every_round (b : Board I W) {es v out} (run : Executes b zeroed es v out) :
    EveryRound b es v out := by
  intro f bad
  obtain ⟨fw,layer⟩ := RushFrontSafe.execution_access b run
  rw [RushFrontSafe.ForwardAudit,dif_pos f,if_neg (by rw [bad]; decide)] at fw
  obtain ⟨ne,_,front⟩ := fw
  obtain ⟨_,_,passes,_⟩ := (rear b run).2.2.2 f bad
  refine ⟨ne,?_⟩
  intro j a ds d tail eq M c pref post
  have md : d∈roundsUsed j := by rw [eq]; simp
  have ok := entries_ok b f ne md (passes d md)
  have e : es=pref++(entries j.adj W.robot W.holes a d.2).1++post := by
    have e : es=firstLog I W++setup I (line I W) W.holes++
        (roundsUsed j).flatMap (RushFrontSafe.stageOps j a)++[.output v out] := front.1
    rw [e,eq]
    simp only [pref,post,List.flatMap_append,List.flatMap_cons,RushFrontSafe.stageOps,
      RushFrontSafe.entry,List.append_assoc,List.cons_append,List.nil_append]
  refine ⟨ok,e,exact_cells ok,?_,fun t m => ⟨round_controls b f ne md _ m,
    (front.2.2.2.2.1 d md).2 t m,layer f ne d md t m⟩⟩
  intro p q x cut i old
  obtain ⟨ix,mo,mn,r,hr⟩ := entry_write j d ok p q x cut
  refine ⟨ix,mo,mn,r++post,?_⟩
  rw [e,hr]
  simp only [List.append_assoc,i,old,M,a]

theorem combined (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧ RunAudit b es v out ∧
      RushOwners.Full b es v out ∧ Rear b es v out ∧ RushFrontSafe.ForwardAudit b es v out ∧
      FileSafe b es v out ∧ Whole b es ∧ ByPosition b es ∧ EveryRound b es v out ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b := by
  obtain ⟨es,v,out,r,ex,au,own,re,fr,file,w,loc,rest⟩ := verified b
  exact ⟨es,v,out,r,ex,au,own,re,fr,file,w,loc,every_round b r,rest⟩
#print axioms exact_updates
#print axioms exact_sweep
#print axioms exact_cells
#print axioms every_round
#print axioms combined
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
