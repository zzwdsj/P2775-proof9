import FinalIntegrationInitial
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Header and footer delimit the owner's adjacency scan, without a bucket push.
inductive Mark where
  | header (u : Nat)
  | push (u p d : Nat)
  | edge (v : Nat) (checks : Log)
  | leave (tail : Log)

def markOp (A : Holes) : Mark → Log
  | .header _ => []
  | .push u p d => [.calc "collect.push" [u,p,d,(A u).toNat]]
  | .edge _ l | .leave l => l

def tick : Mark → Tick
  | .header u | .push u _ _ => .enter u
  | .edge v _ => .edge v
  | .leave _ => .leave

def depth (H : Holes) : Mark → Option Nat
  | .push u _ d => if H u then some d else none
  | _ => none

def children (allow : Nat → Bool) (checks : Nat → Log) (body : Nat → List Mark)
    (vs : List Nat) :=
  vs.flatMap fun v => Mark.edge v (checks v) :: (if allow v then body v else [])

def gather (g : Nat → List Nat) : Nat → Nat → Nat → Nat → List Mark
  | 0,_,_,_ => []
  | k+1,u,p,d =>
    .push u p d :: (children (· != p) (fun v => [.test "v!=p" (decide (v≠p))])
      (fun v => gather g k v u (d+1)) (g u) ++ [.leave [.test "collect.range" false]])

theorem gather_eq (g : Nat → List Nat) (A : Holes) (k u p d : Nat) :
    (gather g k u p d).flatMap (markOp A)=TraceFinal.collect g A k u p d ∧
    (gather g k u p d).map tick=collectTicks g k u p := by
  induction k generalizing u p d with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [gather,TraceFinal.collect,collectTicks]
    simp only [children,Phys.sweep,List.flatMap_cons,List.map_cons,List.flatMap_append,
      List.map_append,markOp,tick,List.flatMap_nil,List.map_nil,List.append_nil,
      List.flatMap_assoc,List.map_flatMap,List.cons_append,List.nil_append]
    have e (v : Nat) : (if v != p then gather g k v u (d+1) else []).flatMap (markOp A)=
        if v=p then [] else TraceFinal.collect g A k v u (d+1) := by
      by_cases h : v=p <;> simp [h,ih]
    have t (v : Nat) : (if v != p then gather g k v u (d+1) else []).map tick=
        if v != p then collectTicks g k v u else [] := by
      split <;> simp [ih]
    simp only [e,t,true_and]
#print axioms gather_eq

theorem child_depth (H : Holes) (allow : Nat → Bool) (checks : Nat → Log)
    (body : Nat → List Mark) (vs : List Nat) :
    (children allow checks body vs).filterMap (depth H)=
      (vs.filter allow).flatMap fun v => (body v).filterMap (depth H) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    unfold children at *
    cases h : allow v <;> simp [h,depth,List.filterMap_append,ih]
#print axioms child_depth

theorem gather_depth (G : Adj T) (H : Holes) (k u d : Nat) (vu : T.valid u)
    (nu : u≠T.root) :
    (gather G.g k u (T.par u) d).filterMap (depth H)=G.collect H k u d := by
  induction k generalizing u d with
  | zero => rfl
  | succ k ih =>
    rw [gather,Adj.collect,List.filterMap_cons,List.filterMap_append,child_depth]
    have e : ((G.g u).filter (· != T.par u)).flatMap (fun v =>
        (gather G.g k v u (d+1)).filterMap (depth H)) =
        (G.kids u).flatMap fun v => G.collect H k v (d+1) := by
      apply congrArg List.flatten
      apply List.map_congr_left
      intro v m
      obtain ⟨vv,nv,par⟩ := (G.kid vu nu).mp m
      have z := ih v (d+1) vv nv
      rw [par] at z
      exact z
    rw [e]
    cases h : H u <;> simp [depth,h]
#print axioms gather_depth

def group (G : Adj T) (u : Nat) (allow : Nat → Bool) (checks : Nat → Log) (tail : Log) :=
  Mark.header u :: (children allow checks
    (fun v => gather G.g T.vertices.length v u 1) (G.g u) ++ [.leave tail])

theorem group_eq (G : Adj T) (A : Holes) (u : Nat) (allow : Nat → Bool)
    (checks : Nat → Log) (tail : Log) :
    (group G u allow checks tail).map tick=groupTicks G u allow ∧
    (group G u allow checks tail).flatMap (markOp A)=
      (G.g u).flatMap (fun v => checks v ++
        if allow v then TraceFinal.collect G.g A T.vertices.length v u 1 else []) ++ tail := by
  have e (v : Nat) : (if allow v then gather G.g T.vertices.length v u 1 else []).flatMap
      (markOp A)=if allow v then TraceFinal.collect G.g A T.vertices.length v u 1 else [] := by
    split <;> simp [gather_eq]
  have t (v : Nat) : (if allow v then gather G.g T.vertices.length v u 1 else []).map tick=
      if allow v then collectTicks G.g T.vertices.length v u else [] := by
    split
    · exact (gather_eq _ A ..).2
    · rfl
  simp only [group,groupTicks,Phys.sweep,children,List.map_cons,List.map_append,
    List.map_flatMap,List.flatMap_assoc,List.flatMap_cons,List.flatMap_append,tick,markOp,
    List.map_nil,List.flatMap_nil,List.nil_append,List.append_nil,e,t,true_and]
#print axioms group_eq

theorem group_depth (G : Adj T) (H : Holes) (u : Nat) (allow : Nat → Bool)
    (checks : Nat → Log) (tail : Log)
    (kids : ∀ v∈(G.g u).filter allow, T.valid v ∧ Child T.par T.root u v) :
    (group G u allow checks tail).filterMap (depth H)=
      ((G.g u).filter allow).flatMap fun v => G.collect H T.vertices.length v 1 := by
  simp only [group,List.filterMap_cons,List.filterMap_append,child_depth,depth,
    List.filterMap_nil,List.append_nil]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v m
  obtain ⟨vv,nv,par⟩ := kids v m
  have z := gather_depth G H T.vertices.length v 1 vv nv
  rw [par] at z
  exact z
#print axioms group_depth
end P2775Temporal.Scan.FinalIntegration
