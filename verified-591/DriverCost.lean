import ForkScanCost
import TreeCost
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {W : World}

theorem Job.attempts (j : Job T W) :
    j.execute.bills.length=1 ∨ (80≤T.vertices.length ∧ T.vertices.length<1000 ∧
      Rounds T.vertices.length .small 0 0 j.execute.bills.length) := by
  by_cases h : 80≤T.vertices.length
  · have eq := congrArg Prod.fst j.execute_spec.1
    change j.execute.bills.length=j.solve.1 at eq
    rw [eq,Job.solve,if_pos h]
    exact .inr ⟨h,j.hi,(j.driver_spec h 9 {} .small (by decide) (by decide) (by decide)).1⟩
  left
  rw [Job.execute,if_neg h,Job.play]
  dsimp only
  split <;> rfl
#print axioms Job.attempts

def Adj.rearBill (G : Adj T) (s : Nat) :=
  let xs := G.kids s
  let kids := fun a => (G.rearScan a).2
  let pairs := 2*visitsAt T s xs+
    (xs.map fun a => visitsAt T (G.rearScan a).1 (kids a)).sum
  rearCharge T.vertices.length (2+xs.length) (2*xs.length+(xs.flatMap kids).length) pairs

def Job.charge (j : Job T W) :=
  preprocessing T.vertices.length +
  j.execute.bills.length*j.adj.rearBill W.robot+j.execute.bills.sum

theorem Job.execution_cost (j : Job T W) :
    let n := T.vertices.length
    j.charge≤10000000*(n*n)*n ∧ peakCells n≤500*(n*n) := by
  exact tree_cost (j.adj.child_list j.vs) (fun a => (j.adj.rearScan a).1)
    (fun a => (j.adj.rearScan a).2)
    (fun a m => (j.adj.scanned j.vs j.ns a m).1)
    (fun a m => (j.adj.scanned j.vs j.ns a m).2)
    j.va j.execute_spec.2.2 j.attempts
#print axioms Job.execution_cost

theorem Job.execution_bounds (j : Job T W) :
    let n := T.vertices.length
    1≤j.execute.bills.length ∧ j.execute.bills.length≤9 ∧
    j.execute.loc=blank.loc ∧ Optimal T W j.execute.answer ∧
    j.charge≤10000000*(n*n)*n ∧ peakCells n≤500*(n*n) := by
  have h := j.solve_spec
  rw [← j.execute_spec.1] at h
  exact ⟨h.1,h.2.1,j.execute_spec.2.1,h.2.2,j.execution_cost⟩
#print axioms Job.execution_bounds
end Scan
end P2775Temporal
