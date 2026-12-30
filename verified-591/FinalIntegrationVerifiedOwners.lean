import FinalIntegrationScoreEvents
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def ExactFront (j : Job T W) (a : ForwardTables) :=
  let n := T.vertices.length
  let K := a.count targets 1
  let H := a.count holes 1
  ∀ d∈order j a zeroed, ForkCuts j a d ∧
    ∀ v∈segments j a d,
      ExactPart a n K H v ∧ ScoreEvents a n K H v ∧ Scope (locals n v) [] (frontActs n v) [] ∧
      frontWork n v≤rate a n v ∧
      ∃ l r, bodyLog j a zeroed d=l++expand a zeroed n K H v++r

theorem exact_front (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    ExactFront j a := by
  unfold ExactFront
  intro n K H d md
  refine ⟨fork_scope_steps j u d,?_⟩
  intro v mv
  obtain ⟨_,trim,_,cut⟩ := all_parts j u d md v mv
  rw [order,(driver_cut j u zeroed).2] at md
  have ok := ((pass_projection j u zeroed md).2.2.2.2 v mv).1
  exact ⟨no_extra_add (treePlan j.va j.vs j.ns) u (by decide) d.1 v mv ok,
    scored_part ok trim,front_scope _ _,front_debit ..,cut⟩
#print axioms exact_front

def SetupCuts (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t) :=
  let j := b.job f ne
  let a := I.tables (line I W) W.holes
  let n := I.tree.vertices.length
  let rs := rows I.tree W.robot W.holes
  let D := rs.length
  tableDebit n D (rs.map targets).sum (rs.map holes).sum (decide (80≤n))=tableFee j ∧
  (80≤n → Scope (2*((D+1)*(n+1))+(n+1)) [] (tableActs n D) []) ∧
  ∀ i, i≤I.tree.dep W.robot →
    let l := sideTrace j a i
    l.flatMap (markOp W.holes)=sideOps I (line I W) W.holes i ∧
    Balanced (l.map tick) ∧
    ∀ x y, l=x++y →
      ∃ s, frames (x.map tick) []=some s ∧ frames (y.map tick) s=some [] ∧
        10*s.length≤10*(n+1) ∧
        2+4*(x.filterMap (depth W.holes)).length+
          4*(x.filterMap (depth fun v => !W.holes v)).length≤sideStore j i

theorem setup_cuts (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t) :
    SetupCuts b f ne := by
  unfold SetupCuts
  intro j a n rs D
  refine ⟨setup_debit j,fun _ => (table_scope ..).1,?_⟩
  intro i hi l
  have bal : Balanced (l.map tick) := group_frames _ _ _ _ _
  refine ⟨side_ops b f ne i hi,bal,?_⟩
  intro x y e
  have h : l.map tick=x.map tick++y.map tick := by rw [e,List.map_append]
  rw [h] at bal
  obtain ⟨s,w,z,g⟩ := frame_cut bal
  have m := side_eq j a i hi
  have size (H : Holes) : (x.filterMap (depth H)).length≤(binsAt j i H).length := by
    rw [← m.2 H,show sideTrace j a i=x++y from e,List.filterMap_append,List.length_append]
    omega
  have le : active (x.map tick)≤n := by
    have a := (side_included j i hi)
    have r := forest_ok j
    have sub : (visitRow j i).Sublist (visitForest j) := by
      have k : i∈List.range (I.tree.dep W.robot+1) := List.mem_range.mpr (by omega)
      obtain ⟨l,r,e⟩ := List.append_of_mem k
      unfold visitForest
      rw [e,List.flatMap_append,List.flatMap_cons]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    exact (tick_prefix j a (r.1.sublist sub) (fun _ q => r.2.1 (sub.subset q))
      _ _ (m.1.symm.trans h)).2.2.2.1
  have := size W.holes
  have := size fun v => !W.holes v
  exact ⟨s,w,g,by omega,by unfold sideStore; omega⟩
#print axioms setup_cuts

def ExtendedAudit (b : Board I W) (es : Log) (v : Int) (out : String) :=
  let core := (solve b zeroed).1
  let a := I.tables (line I W) W.holes
  Balanced (ticks (search I W)) ∧
  (∀ x y, search I W=x++y → ∃ m, frames (ticks x) []=some m ∧
    m.length=active (ticks x) ∧ frames (ticks y) m=some [] ∧
    inputSlots I.adjacency+2*I.n+(lineVec (ticks x)).cap+(lineVec (ticks x)).cap+
      10*(m.length+1)+64≤peakCells I.n) ∧
  es=core++[.output v out] ∧
  if f : W.holes W.robot=true then
    if (line I W).all W.holes then tape es=[] else
    ∃ ne : W.robot≠I.t, let j := b.job f ne
      let refs := fun _ : Nat => treeRefs j
      let ps := bills (order j a zeroed) (fun k => bindPath j a (refs k))
      let slack := (ps.map fun _ => unusedKeys j a (treeRefs j)).sum+
        (((batches j).map scalarBill).sum-controlSpend dpStart (tape core))
      SetupCuts b f ne ∧ SeenScopes j a ∧ CombinedCuts j a core ∧ ExactFront j a ∧
      BoundComparisons j a refs ∧ SourcePasses j ps ∧
      reduced j a I.n core v out+slack=sourceCost j I.n ps ∧
      reduced j a I.n core v out≤1441296000*(I.tree.vertices.length*I.tree.vertices.length)*I.tree.vertices.length
  else tape es=[]

theorem extended_audit (b : Board I W) {es : Log} {v : Int} {out : String}
    (run : Executes b zeroed es v out) : ExtendedAudit b es v out := by
  unfold ExtendedAudit
  intro core a
  have bal : Balanced (ticks (search I W)) := by
    unfold search
    split
    · exact dfs_frames _ _ _ _ _ _
    · exact fun _ => rfl
  have e : es=core++[.output v out] := run.2.1
  refine ⟨bal,?_,e,?_⟩
  · intro x y cut
    have w : ticks (search I W)=ticks x++ticks y := by rw [cut]; exact List.filterMap_append
    rw [w] at bal
    obtain ⟨s,f,g,h⟩ := frame_cut bal
    have z := (initial_projection b).2.2 x [] y (by simpa using cut)
    rw [List.append_nil] at z
    exact ⟨_,f,g,h,by rw [g]; exact z⟩
  · have full := whole_capacity b run
    unfold FullDP at full
    split at full
    · rename_i f
      rw [dif_pos f]
      split at full
      · rename_i h
        rw [if_pos h]; exact full
      · rename_i h
        rw [if_neg h]
        obtain ⟨ne,r,_⟩ := full
        have u := I.located b.start (I.path_spec b.start) W.holes
        have same : tape es=tape core := by rw [e,tape,strip_app]; exact List.append_nil _
        rw [same] at r
        exact ⟨ne,setup_cuts b f ne,actual_scopes _ u,owners_cover _ u r,exact_front _ u,
          reduced_debit _ u I.n core v out r⟩
    · rename_i f
      rw [dif_neg f]; exact full
#print axioms extended_audit

theorem verified_owners (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧ RunAudit b es v out ∧
      (∀ l w s, Executes b zeroed l w s → l=es ∧ w=v ∧ s=out) ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      out=(match b.numeric with
        | none => "No solution!\n"
        | some c => toString (c:Int) ++ "\n") ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b ∧ Initial I W ∧ Branch b es v out ∧ FullDP b es ∧
      (∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t),
        let j := b.job f ne
        ScopeEvidence j (I.tables (line I W) W.holes) ∧
        ∀ x∈j.adj.kids W.robot,
          let z := endpoint j.adj W.robot x
          XorSafe I z.node W.robot z.path ∧
          (chainOps j.adj.g W.holes (decide (3≤(j.adj.g z.node).length)) W.robot ⟨0,0,0⟩
            (z.path++[z.node])).filterMap hAccess=
            z.path++(if 3≤(j.adj.g z.node).length then [z.node] else [])) ∧
      (∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t),
        let t := I.tables (line I W) W.holes
        let j := b.job f ne
        ∀ d∈order j t zeroed, ∀ v∈segments j t d,
          Replay t I.tree.vertices.length (t.count targets 1) (t.count holes 1) v) := by
  obtain ⟨es,v,out,run,rest⟩ := verified_execution b
  exact ⟨es,v,out,run,extended_audit b run,rest⟩
#print axioms verified_owners

end P2775Temporal.Scan.FinalIntegration
