import FinalIntegrationGroups
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def sideTrace (j : Job T W) (a : ForwardTables) (i : Nat) :=
  let l := ascent T W.robot
  let u := l i
  let D := T.dep W.robot
  let checks := fun v =>
    (if i=0 then [] else [Op.read "line" (i-1) (l (i-1))]) ++
      if i≠0 ∧ v=l (i-1) then [] else
        if i=D then [] else [Op.read "line" (i+1) (l (i+1))]
  group j.adj u (fun v => decide ((0<i → v≠l (i-1)) ∧ (i<D → v≠l (i+1)))) checks
    [.read "tasks" (i+1) (a.count targets (i+1)),.write "tasks" i (a.count targets i),
     .read "holes" (i+1) (a.count holes (i+1)),.read "h" u (W.holes u).toNat,
     .write "holes" i (a.count holes i)]

theorem side_eq (j : Job T W) (a : ForwardTables) (i : Nat) (hi : i≤T.dep W.robot) :
    (sideTrace j a i).map tick=sideTicks j i ∧
    ∀ H : Holes, (sideTrace j a i).filterMap (depth H)=binsAt j i H := by
  refine ⟨(group_eq _ W.holes ..).1,?_⟩
  intro H
  unfold sideTrace
  dsimp only
  rw [group_depth _ _ _ _ _ _ (fun _ m => j.adj.side_child j.vs hi m)]
  unfold binsAt sideArray
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v m
  obtain ⟨vv,nv,par⟩ := j.adj.side_child j.vs hi m
  have e := j.adj.collect_at H T.vertices.length 1 vv nv
  rw [par] at e
  exact e.symm
#print axioms side_eq

theorem side_ops (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t)
    (i : Nat) (hi : i≤I.tree.dep W.robot) :
    (sideTrace (b.job f ne) (I.tables (line I W) W.holes) i).flatMap (markOp W.holes)=
      sideOps I (line I W) W.holes i := by
  have hh := I.found_line b.start (I.path_spec b.start)
  have e : ∀ k, k≤I.tree.dep W.robot → listLine (line I W) k=ascent I.tree W.robot k := hh.2
  have d : (I.tables (line I W) W.holes).D=I.tree.dep W.robot := hh.1
  have n : I.tree.vertices.length=I.n := List.length_range
  unfold sideTrace sideOps
  dsimp only
  rw [(group_eq ..).2,d,e i hi,n]
  apply congrArg (· ++ _)
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v _
  rw [e (i-1) (by omega)]
  by_cases last : i=I.tree.dep W.robot
  · simp only [last,if_true,decide_eq_true_eq,List.append_assoc]
    all_goals repeat' first | rfl | omega | split
  · rw [e (i+1) (by omega)]
    simp only [decide_eq_true_eq,List.append_assoc]
    all_goals repeat' first | rfl | omega | split
#print axioms side_ops

def backwards (j : Job T W) (a : ForwardTables) :=
  (List.range (T.dep W.robot+1)).reverse.flatMap (sideTrace j a)

theorem backwards_eq (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t) :
    let j := b.job f ne
    let t := I.tables (line I W) W.holes
    let l := backwards j t
    l.map tick=setupTicks j ∧
    l.flatMap (markOp W.holes)=
      (List.range (t.D+1)).reverse.flatMap (sideOps I (line I W) W.holes) ∧
    ∀ x y, l=x++y → x.length≤forestWork j ∧ (starts (x.map tick)).Nodup := by
  intro j t l
  have m : l.map tick=setupTicks j := by
    unfold l backwards setupTicks
    rw [List.map_flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun i h => (side_eq j t i (Nat.le_of_lt_succ (List.mem_range.mp
      (List.mem_reverse.mp h)))).1
  refine ⟨m,?_,?_⟩
  · have d : t.D=I.tree.dep W.robot := (I.found_line b.start (I.path_spec b.start)).1
    unfold l backwards
    rw [List.flatMap_assoc,d]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun i h => side_ops b f ne i (Nat.le_of_lt_succ (List.mem_range.mp
      (List.mem_reverse.mp h)))
  · intro x y eq
    rw [eq,List.map_append] at m
    have h := side_prefix j _ _ m.symm
    exact ⟨by simpa using h.1,h.2.1⟩
#print axioms backwards_eq
end P2775Temporal.Scan.FinalIntegration
