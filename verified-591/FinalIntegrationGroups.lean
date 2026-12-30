import FinalIntegrationCollect
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def plain : Mark → Prop
  | .header _ => False
  | _ => True

theorem gather_plain (g : Nat → List Nat) (k u p d : Nat) :
    ∀ x∈gather g k u p d, plain x := by
  induction k generalizing u p d with
  | zero => simp [gather]
  | succ k ih =>
    intro x m
    rw [gather] at m
    rcases List.mem_cons.mp m with rfl|m
    · trivial
    rcases List.mem_append.mp m with m|m
    · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp m
      rcases List.mem_cons.mp h with rfl|h
      · trivial
      split at h
      · exact ih _ _ _ _ h
      · contradiction
    · obtain rfl := List.mem_singleton.mp m
      trivial
#print axioms gather_plain

theorem colour_count (G : Adj T) (u : Nat) (allow : Nat → Bool)
    (checks : Nat → Log) (tail : Log) (A : Holes) :
    ((group G u allow checks tail).filterMap (depth A)).length=
      ((starts (groupTicks G u allow)).tail.filter A).length := by
  have aux (l : List Mark) (ok : ∀ x∈l, plain x) :
      (l.filterMap (depth A)).length=((starts (l.map tick)).filter A).length := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have e := ih fun y m => ok y (.tail _ m)
      have b := ok x (.head _)
      unfold starts at *
      cases x with
      | header => contradiction
      | push v p d => cases h : A v <;> simp [tick,depth,h,e]
      | edge | leave => exact e
  rw [← (group_eq G A u allow checks tail).1]
  unfold group
  refine aux (children allow checks (fun v => gather G.g T.vertices.length v u 1) (G.g u) ++ [.leave tail]) ?_
  intro x m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp m
    rcases List.mem_cons.mp h with rfl|h
    · trivial
    split at h
    · exact gather_plain _ _ _ _ _ _ h
    · contradiction
  · obtain rfl := List.mem_singleton.mp m
    trivial
#print axioms colour_count

def mask (T : RootedTree) (u : Nat) (skip : Option Nat) (v : Nat) :=
  decide (v≠T.par u ∧ some v≠skip)

def rootTrace (G : Adj T) (A : Holes) (name : String) (u : Nat) (skip : Option Nat) :=
  let checks := fun v => [Op.test "v!=parent" (decide (v≠T.par u))] ++
    (if v≠T.par u ∧ skip.isSome then [.test "v!=skip" (decide (some v≠skip))] else [])
  let bin := fun H => ((G.g u).filter (mask T u skip)).flatMap
    fun v => G.collect H T.vertices.length v 1
  let occ := bin (fun v => !A v)
  let free := bin A
  group G u (mask T u skip) checks [.test "roots.range" false,
    .sort (name++".0") occ (ordered occ),.sort (name++".1") free (ordered free)]

def groupCharge (A : Holes) (l : List Mark) :=
  l.length+colourFee (l.filterMap (depth A))+colourFee (l.filterMap (depth fun v => !A v))

theorem root_eq (j : Job T W) (name : String) (u : Nat) (skip : Option Nat)
    (vu : T.valid u) (nu : u≠T.root) :
    let l := rootTrace j.adj W.holes name u skip
    l.flatMap (markOp W.holes)=collectRoots j.adj W.holes name u skip ∧
    l.map tick=groupTicks j.adj u (mask T u skip) ∧
    groupCharge W.holes l=groupFee j u (mask T u skip) ∧
    ∀ H : Holes, l.filterMap (depth H)=
      ((j.adj.g u).filter (mask T u skip)).flatMap fun v => j.adj.collect H T.vertices.length v 1 := by
  intro l
  have h : l.map tick=groupTicks j.adj u (mask T u skip) := (group_eq _ W.holes ..).1
  refine ⟨?_,h,?_,?_⟩
  · unfold l rootTrace
    dsimp only
    rw [(group_eq ..).2]
    simp only [collectRoots,mask,List.append_assoc]
    rfl
  · have n := congrArg List.length h
    rw [List.length_map] at n
    unfold groupCharge groupFee colourFee
    rw [n]
    unfold l rootTrace
    simp only [colour_count]
  · intro H
    apply group_depth
    intro v m
    obtain ⟨e,hv⟩ := List.mem_filter.mp m
    exact (j.adj.kid vu nu).mp (List.mem_filter.mpr
      ⟨e,bne_iff_ne.mpr (of_decide_eq_true hv).1⟩)
#print axioms root_eq

theorem fork_charges (j : Job T W) (z : Seed) (hz : z∈j.adj.seeds W.robot) (v : Nat) :
    let u := (invocation z).center W.robot
    let y := tip z
    let run := rootTrace j.adj W.holes
    innerFee j z=groupCharge W.holes (run "inner" y none)+8 ∧
    peerFee j z=groupCharge W.holes (run "peer" u (some y))+1 ∧
    deepFee j v=followTests j.adj (T.vertices.length+1-T.dep v) v+
      groupCharge W.holes (run "other" W.robot (some v))+
      (j.adj.g (j.adj.rearScan v).1).length+6 := by
  intro u y run
  obtain ⟨vu,nu,kid⟩ := seed_site j.adj j.vs j.ns hz
  obtain ⟨vy,ny,par⟩ := (j.adj.kid vu nu).mp kid
  have no : mask T y none=(· != u) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp [mask,y,par,u]
  have yes (a b : Nat) : mask T a (some b)=(fun w => w != T.par a && w != b) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp [mask]
  unfold run
  rw [(root_eq j "inner" y none vy ny).2.2.1,(root_eq j "peer" u (some y) vu nu).2.2.1,
    (root_eq j "other" W.robot (some v) j.vs j.ns).2.2.1,no,yes,yes]
  exact ⟨rfl,rfl,rfl⟩
#print axioms fork_charges
end P2775Temporal.Scan.FinalIntegration
