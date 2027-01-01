import Std
namespace P2775Temporal
namespace Scan
variable {n k h m r : Nat}

theorem sq_pos (p : 0<n) : 1≤n*n ∧ n≤n*n :=
  ⟨Nat.mul_pos p p,by simpa using Nat.mul_le_mul_left n p⟩
#print axioms sq_pos

theorem cells (p : 0<n) (tk : k<n) (hh : h<n) (mm : m≤k+1) (rr : r≤n) :
    2*(k+1)*(k+h+1)≤4*(n*n) ∧ 6*m*m≤6*(n*n) ∧
    3*(r+1)*(2*n+1)≤18*(n*n) ∧ (n+1)*(n+1)≤4*(n*n) := by
  have a := Nat.mul_le_mul (show k+1≤n by omega) (show k+h+1≤2*n by omega)
  have b := Nat.mul_le_mul (show m≤n by omega) (show m≤n by omega)
  have c := Nat.mul_le_mul (show r+1≤2*n by omega) (show 2*n+1≤3*n by omega)
  have d := Nat.mul_le_mul (show n+1≤2*n by omega) (show n+1≤2*n by omega)
  simp only [Nat.mul_assoc,Nat.mul_left_comm n 2,Nat.mul_left_comm n 3] at *
  omega
#print axioms cells

-- Number of visits including the final failed test, for a signed inclusive range.
def visits (lo hi : Int) := (hi+1-lo).toNat+1

theorem inner_visits (lo hi : Int) (l : 0≤lo) (u : hi≤(m:Int)) :
    visits lo hi≤2*(1+m) := by unfold visits; omega
#print axioms inner_visits

theorem labels_size {α : Type} (L : List (List α)) (cap : L.length≤4*(n*n))
    (each : ∀ l∈L, l.length≤9) : L.flatten.length≤36*(n*n) := by
  suffices ∀ X : List (List α), (∀ l∈X, l.length≤9) → X.flatten.length≤9*X.length by
    have := this L each
    omega
  intro X
  induction X with
  | nil => simp
  | cons x xs ih =>
    intro ok
    have := ih (fun y hy => ok y (.tail _ hy))
    have := ok x (.head _)
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    omega
#print axioms labels_size
end Scan
end P2775Temporal
