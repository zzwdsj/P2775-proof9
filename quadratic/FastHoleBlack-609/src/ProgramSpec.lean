import BudgetDriver
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

variable {W : World}
def Job.solve (j : Job T W) :=
  if 80≤T.vertices.length then j.driver 9 {} .small else j.driver 1 {} .last

theorem Job.solve_spec (j : Job T W) :
    1≤j.solve.1 ∧ j.solve.1≤9 ∧ Optimal T W j.solve.2 := by
  unfold Job.solve
  split
  · rename_i large
    obtain ⟨r,ok⟩ := j.driver_spec large 9 {} .small (by decide) (by decide) (by decide)
    have pos {k l h : Nat} {s : Phase} (q : Rounds T.vertices.length s l h k) : 1≤k := by
      cases q <;> omega
    exact ⟨pos r,nine_rounds r large j.hi,ok⟩
  · rename_i small
    have endB : (j.attempt {} infCost).1=infCost := by
      have e := policy_end (p:={}) (B:=infCost) j.hi (treePlan j.va j.vs j.ns)
        (j.adj.start W.robot W.holes infCost)
      exact e.resolve_right (fun h => small h.1)
    rw [Job.driver]
    dsimp only [phaseBudget]
    rw [if_pos (Or.inr endB)]
    exact ⟨Nat.le_refl _,show 1≤9 by decide,j.adj.stop j.vs j.ns j.va j.ha j.hi
      (cppPolicy T.vertices.length {}) infCost (.inr endB)⟩
#print axioms Job.solve_spec

theorem empty_exit {rs : List Layer} (q : LoopPlan rs) (p : Trials) (n B : Nat) :
    q.run (cppPolicy n p) [] B=(B,[]) := by
  induction q with
  | last => rfl
  | station _ _ _ ih => exact ih
  | @chain cs tail _ _ _ _ ih =>
    have e : cppPolicy n p cs tail [] B=B := by simp [cppPolicy]
    rw [LoopPlan.run]
    change (if cppPolicy n p cs tail [] B<B then _ else _)=_
    rw [e,if_neg (Nat.lt_irrefl _)]
    exact ih
#print axioms empty_exit
end Scan
end P2775Temporal
