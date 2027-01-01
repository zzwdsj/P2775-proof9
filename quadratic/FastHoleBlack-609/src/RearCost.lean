import BlockCost
namespace P2775Temporal
namespace Scan
-- Sorted depth vectors, signature comparison (up to n+1 comparisons
-- of two pairs of vectors), adjustment, payment sources and prefix tables.
def forkSetup (n : Nat) := 8*n + 2*sortCharge n
def childSetup (n : Nat) := 16*n + 4*sortCharge n + (n+1)*(2*n+3)
def payment (n : Nat) := 12 + 16*(n+1) + 2*sortCharge (4*n+3) + (n+1)*(n+2)
def perM (n : Nat) := 14*(n+1)+2*sortCharge n+6*6*payment n
def rearCharge (n roots ys pairs : Nat) :=
  3*(6*(n*n)) + 10*(n+1) + sortCharge n +
  roots*(4*n+forkSetup n) + ys*childSetup n + pairs*perM n

variable {n : Nat}

theorem payment_cost (p : 0<n) : payment n≤200*(n*n) := by
  have := sq_pos p
  have a := Nat.mul_le_mul (show 4*n+3+1≤8*n by omega) (show 4*n+3+1≤8*n by omega)
  have b := Nat.mul_le_mul (show n+1≤2*n by omega) (show n+2≤3*n by omega)
  unfold payment sortCharge
  rw [Nat.mul_mul_mul_comm 8 n 8 n] at a
  rw [Nat.mul_mul_mul_comm 2 n 3 n] at b
  omega
#print axioms payment_cost

theorem rear_cost {roots ys pairs : Nat} (p : 0<n) (hr : roots≤3*n)
    (hy : ys≤3*n) (hm : pairs≤3*n) :
    rearCharge n roots ys pairs≤30000*(n*n)*n := by
  have := sq_pos p
  have := sort_size (Nat.le_refl _) p
  have := payment_cost p
  have b := Nat.mul_le_mul (show n+1≤2*n by omega) (show 2*n+3≤5*n by omega)
  rw [Nat.mul_mul_mul_comm 2 n 5 n] at b
  have a := Nat.mul_le_mul hr (show 4*n+forkSetup n≤20*(n*n) by unfold forkSetup; omega)
  have c := Nat.mul_le_mul hy (show childSetup n≤50*(n*n) by unfold childSetup; omega)
  have d := Nat.mul_le_mul hm (show perM n≤7300*(n*n) by unfold perM; omega)
  have e : n*n≤n*n*n := by simpa using Nat.mul_le_mul_left (n*n) p
  rw [Nat.mul_mul_mul_comm 3 n, Nat.mul_comm n (n*n)] at a c d
  unfold rearCharge
  rw [Nat.mul_assoc 30000]
  omega
#print axioms rear_cost
end Scan
end P2775Temporal
