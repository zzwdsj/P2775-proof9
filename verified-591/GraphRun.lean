import RawMoves
import RunDriver
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable (I : InputTree) {W : World}

noncomputable def InputTree.adjacency : Adj I.tree :=
  ⟨I.g,fun _ v => I.nd _ (I.valid_iff.mp v),fun _ v _ => I.edges (I.valid_iff.mp v)⟩

structure Board (I : InputTree) (W : World) : Prop where
  start : W.robot<I.n
  valid : ∀ x, W.holes x=true → x<I.n
  small : I.n<1000

variable {I}
noncomputable def Board.job (b : Board I W) (f : W.holes W.robot=true)
    (ne : W.robot≠I.t) : Job I.tree W :=
  ⟨I.adjacency,I.valid_iff.mpr b.start,ne,fun _ m => I.valid_iff.mpr (b.valid _ m),f,
    by simpa [InputTree.tree] using b.small⟩

-- The early returns do not allocate a job or run entries.
noncomputable def Board.run (b : Board I W) : Option Nat :=
  if f : W.holes W.robot=true then
    match pathFrom I.g I.n I.t W.robot with
    | .hit line =>
      if line.all W.holes then some (line.length-1)
      else if ne : W.robot≠I.t then (b.job f ne).execute.answer else none
    | _ => none
  else none

theorem Job.execute_optimal {T : RootedTree} (j : Job T W) :
    Optimal T W j.execute.answer := by
  have e := congrArg Prod.snd j.execute_spec.1
  change j.execute.answer=j.solve.2 at e
  rw [e]
  exact j.solve_spec.2.2
#print axioms Job.execute_optimal

theorem Board.run_spec (b : Board I W) (B : Nat) :
    I.within W B ↔ ∃ c, b.run=some c ∧ c≤B := by
  unfold Board.run
  by_cases f : W.holes W.robot=true
  · rw [dif_pos f,I.path_spec b.start]
    dsimp only
    split
    · rename_i ok
      rw [I.free_cost b.start ok]
      simp
    · rename_i blocked
      have ne : W.robot≠I.t := by
        intro e
        rw [e] at f blocked
        simp [I.at_target,f] at blocked
      rw [dif_pos ne,I.within_iff f]
      exact (b.job f ne).execute_optimal B
  rw [dif_neg f]
  simp [InputTree.within,f]
#print axioms Board.run_spec

theorem Board.no_job (b : Board I W) (f : W.holes W.robot=true)
    (e : W.robot=I.t) : b.run=some 0 := by
  unfold Board.run
  rw [dif_pos f,I.path_spec b.start]
  have q : I.route W.robot=[] := e.symm ▸ I.at_target
  simp [q,f]
#print axioms Board.no_job
end Scan
end P2775Temporal
