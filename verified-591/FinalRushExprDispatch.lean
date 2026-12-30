import FinalRushExprStages
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

variable {d : StageData}

def initial (j : Job T W) := j.adj.sideDepths W.holes W.robot++[0]

inductive RearLog (I : InputTree) (j : Job I.tree W) (a : ForwardTables) (M B : Nat) : Log → Prop where
  | direct : (initial j).length≤999 → PrefixSteps (initial j) →
      AllIn (RushRearSafe.Buf (fun _ _ => False)) (prefixOps "p" (initial j)) →
      RearLog I j a M B ([.vector "base" (.make ((initial j).length-1)),
        .vector "base" (.push ((initial j).length-1))]++prefixOps "p" (initial j))
  | read {l : Nat} : Index l (cppPrefix (initial j)).length → Machine ((l:Int)+1) →
      Machine (((cppPrefix (initial j))[l]?.getD 0:Int)+l) →
      RearLog I j a M B [.read "p" l ((cppPrefix (initial j))[l]?.getD 0)]
  | last : RearLog I j a M B [.test "l<len(p)" false]
  | stage {l} : StageLog I W a l → RearLog I j a M B l
  | key {p q z fresh} : traceKeys j a=p++.emplace z fresh::q →
      Index (tip z) I.n → Index (W.holes (tip z)).toNat 2 →
      AllIn (RootOp I W.holes) (collectRoots j.adj W.holes "inner" (tip z) none) →
      (∀ stored : List Seed, (∀ y, y∈stored ↔ y∈liveNodes p z) →
        (fresh=true ↔ ∀ y∈stored, rushLess (seedVectors j z) (seedVectors j y) ∨
          rushLess (seedVectors j y) (seedVectors j z))) →
      RearLog I j a M B (collectRoots j.adj W.holes "inner" (tip z) none++[keyOp j z fresh])
  | peer {z} : z∈kept j a →
      AllIn (RootOp I W.holes)
        (collectRoots j.adj W.holes "peer" ((invocation z).center W.robot) (some (tip z))) →
      RearLog I j a M B
        (collectRoots j.adj W.holes "peer" ((invocation z).center W.robot) (some (tip z)))
  | scan {l} : ScanLog j a M B l → RearLog I j a M B l

theorem compile_at (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t)
    (md : d∈roundsUsed (b.job f ne)) (e : Event) (mem : e∈traceKeys (b.job f ne) (tab I W)) :
    let j := b.job f ne
    let a := tab I W
    let M := initWidth I.tree W.robot W.holes
    Checked (RearLog I j a M d.2) M (a.count holes 1) a.D d.2
      (compile j (atSeed j.adj W.robot W.holes a M d.2) e) := by
  intro j a M
  have u : Located a I.tree.vertices.length 1 (rows I.tree W.robot W.holes) :=
    I.located b.start (I.path_spec b.start) W.holes
  cases e with
  | note l => exact .block (.stage (stage_origin b f ne mem))
  | emplace z fresh =>
    have cut : ∃ p q, traceKeys j a=p++.emplace z fresh::q := List.append_of_mem mem
    obtain ⟨p,q,c⟩ := cut
    have proj := (dispatch_eq j (fun _ => []) [] (TraceFinal.stages j.adj W.robot W.holes a)).2
    have raw : z∈actualSeeds j a := by
      rw [actualSeeds,← proj.1]
      exact List.mem_filterMap.mpr ⟨_,mem,by simp [selected]⟩
    rw [raw_eq j u] at raw
    obtain ⟨vu,nu,my⟩ := seed_site j.adj j.vs j.ns (List.mem_filter.mp raw).1
    obtain ⟨vy,ny,_⟩ := (j.adj.kid vu nu).mp my
    have hy := I.valid_iff.mp vy
    have iy := graph_access I b.small _ hy (W.holes (tip z))
    rw [compile]
    refine .cat (.block (.key c iy.1 iy.2.1 (roots b f ne _ _ _ hy ny) (rushEmplace j c))) ?_
    dsimp only
    split
    case isFalse => exact .empty
    rename_i ok
    have mz : z∈kept j a := by
      rw [kept,actualSeeds,← proj.2]
      exact List.mem_filterMap.mpr ⟨_,mem,by simp [selected,ok]⟩
    have idx : Index (I.tree.par W.robot) I.tree.vertices.length := by
      have len : I.tree.vertices.length=I.n := List.length_range
      rw [len]
      exact (graph_access I b.small _ (I.step b.start ne).2.1 false).1
    have hd : a.D<1000 := Nat.lt_trans (I.route_size b.start) b.small
    exact .cat (.block (.peer mz (roots b f ne _ _ _ (I.valid_iff.mp vu) nu)))
      (weaken (scan_at j u hd md idx mz) (fun _ => RearLog.scan))

def entryCode (j : Job T W) (a : ForwardTables) (M B : Nat) :=
  direct (initial j) M (a.count holes 1) B ++
    dispatch j.adj W.robot W.holes (atSeed j.adj W.robot W.holes a M B) []
      (TraceFinal.stages j.adj W.robot W.holes a)

theorem from_sections (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (M B : Nat) :
    (sections j a M B).flatMap (eraseSection j a M B)=entryCode j a M B := by
  rw [sections,List.flatMap_cons,(event_sections j a M B _).1,(dispatched j u M B).1]
  rfl

theorem entry_code (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t)
    (md : d∈roundsUsed (b.job f ne)) (h : Pass (b.job f ne) (tab I W) d) :
    let j := b.job f ne
    let a := tab I W
    let M := entryWidth j a
    Checked (RearLog I j a M d.2) M (a.count holes 1) a.D d.2 (entryCode j a M d.2) := by
  intro j a M
  have u : Located a I.tree.vertices.length 1 (rows I.tree W.robot W.holes) :=
    I.located b.start (I.path_spec b.start) W.holes
  rw [entryCode,← (dispatched j u M d.2).1]
  refine .cat ?_ ?_
  · obtain ⟨len,_,pref,reads⟩ := direct_safe j
    obtain ⟨_,_,_,_,_,_,p,offers,_⟩ := h
    unfold direct
    refine .cat (.cat (.block (.direct len (prefix_steps pref) p)) ?_) (.block .last)
    apply join
    intro l ml
    obtain ⟨ix,store⟩ := offers l ml
    obtain ⟨val,inc⟩ := reads l ml
    refine .cat (.block (.read ix inc ?_)) (.put _ store)
    unfold initial Machine; omega
  · have eq : M=initWidth I.tree W.robot W.holes := h.1
    rw [eq]
    exact join (fun e m => compile_at b f ne md e m)
#print axioms compile_at
#print axioms from_sections
#print axioms entry_code
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
