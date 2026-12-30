import RushContractsOrder
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
variable {T : RootedTree} {W : World} {a : ForwardTables}

-- One concrete binary lexicographical_compare schedule. Count scalar < calls
-- and one terminal inspection on exhaustion. Iterator plumbing is separate.
def rushVecTests : List Nat → List Nat → Nat
  | [],_ | _,[] => 1
  | x::xs,y::ys => if x<y then 1 else if y<x then 2 else 2 + rushVecTests xs ys

theorem rushVecCost (l r : List Nat) :
    rushVecTests l r ≤ 2*(lexRead l r).2 := by
  induction l generalizing r with
  | nil => cases r <;> simp [rushVecTests,lexRead]
  | cons x xs ih =>
    cases r with
    | nil => simp [rushVecTests,lexRead]
    | cons y ys =>
      specialize ih ys
      by_cases h : x=y
      · subst y
        simp [rushVecTests,lexRead]
        omega
      · simp only [rushVecTests,lexRead,if_neg h]
        split
        · omega
        · split <;> omega
#print axioms rushVecCost

-- Scalar bit, both directions on the non-final vector when needed, then last vector.
def rushBinaryTests (x y : Vectors) : Nat :=
  if x.bit=y.bit then
    2 + rushVecTests x.yo y.yo +
      (if (lexRead x.yo y.yo).1 = .lt then 0 else rushVecTests y.yo x.yo) +
      (if (lexRead x.yo y.yo).1 = .eq then rushVecTests x.yf y.yf else 0)
  else if x.bit then 2 else 1

theorem rushBinaryCost (x y : Vectors) : rushBinaryTests x y ≤ 4*(tupleRead x y).2 := by
  have u := rushVecCost x.yo y.yo
  have v := rushVecCost y.yo x.yo
  rw [← (rushVecOrder x.yo y.yo).2.2] at v
  have w := rushVecCost x.yf y.yf
  by_cases h : x.bit=y.bit
  · simp only [rushBinaryTests,tupleRead,if_pos h]
    cases e : (lexRead x.yo y.yo).1 <;> simp <;> omega
  · simp only [rushBinaryTests,tupleRead,if_neg h]
    split <;> decide
#print axioms rushBinaryCost

def rushDirected (x : Vectors) (op : Bool × Vectors) :=
  if op.1 then rushBinaryTests op.2 x else rushBinaryTests x op.2

theorem rushBill (x : Vectors) (ops : List (Bool × Vectors)) :
    2*(x.yo.length+x.yf.length) + (ops.map (rushDirected x)).sum ≤
      4*readCost x (ops.map Prod.snd) := by
  induction ops with
  | nil => simp [readCost]; omega
  | cons op ops ih =>
    have one : rushDirected x op ≤ 4*(tupleRead x op.2).2 := by
      unfold rushDirected
      split
      · rw [(rushTupleOrder x op.2).2.2]
        exact rushBinaryCost .. 
      · exact rushBinaryCost ..
    simp only [readCost,List.map_cons,List.sum_cons] at ih ⊢
    omega
#print axioms rushBill

-- Each Boolean marks a reversed comparator call. Repeated identities are allowed.
theorem rushCutCost (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {p q : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=p++.emplace z b::q)
    (ops : List (Bool × Fin (liveNodes p z).length))
    (limit : ops.length ≤ 2*((liveNodes p z).length+1)) :
    let x := seedVectors j z
    let calls := ops.map fun t => (t.1,seedVectors j ((liveNodes p z).get t.2))
    2*payload j z + (calls.map (rushDirected x)).sum ≤ 4*signature T.vertices.length := by
  intro x calls
  have len := live_length j cut
  have fee := (probe_path j u cut (ops.map Prod.snd) (by rw [List.length_map]; omega)).2.1
  have h := Nat.le_trans (rushBill x calls) (Nat.mul_le_mul_left 4 (read_cost x (calls.map Prod.snd)))
  have eq : calls.map Prod.snd=operandsAt j p z (ops.map Prod.snd) := by
    simp [calls,operandsAt,Function.comp_def]
  rw [eq] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left 4 fee)
#print axioms rushCutCost

end P2775Temporal.Scan.FinalIntegration
