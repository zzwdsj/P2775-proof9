import LoopSizes
namespace P2775Temporal
namespace Scan
-- One charge for a bounded basic block, one element visit/copy, or one
-- scalar comparison. Vector growth charged amortized. Include loop exits.
def sortCharge (z : Nat) := (z+1)*(z+1)
def saveCharge := 4*(9+1)+6
def advanceCharge (q : Nat) := 4*q + 3*(9*q) + 4*36*q
def stationCharge (q C : Nat) :=
  sortCharge C + 3*(C+1) + 36*q*(3*2*3*4*4*(C+2)*(1+saveCharge)) + advanceCharge q
def chainCharge (n r : Nat) :=
  3*(r+1) + 2*(3*(r+1)*(2*n+1)) +
  36*(n*n)*3*(4+r+(r+2)*(2+saveCharge)) + advanceCharge (n*n) + 3*36*(n*n)

variable {n C r : Nat}

theorem sort_size (h : C≤n) (p : 0<n) : sortCharge C≤4*(n*n) :=
  Nat.le_trans (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h))
    (cells p p p (Nat.le_refl _) (Nat.le_refl _)).2.2.2
#print axioms sort_size

theorem station_cost (h : C≤n) (p : 0<n) :
    stationCharge (n*n) C≤1000000*(n*n)*(1+C) := by
  have := sort_size h p
  have := sq_pos p
  generalize n*n=q at *
  change sortCharge C + 3*(C+1) + 36*q*(288*(C+2)*47) + advanceCharge q ≤ _
  rw [Nat.mul_comm _ 47, ← Nat.mul_assoc 47, show 47*288=13536 by decide,
    ← Nat.mul_assoc (36*q), Nat.mul_comm _ 13536, ← Nat.mul_assoc 13536]
  unfold advanceCharge
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm q 2]
  omega
#print axioms station_cost

theorem chain_cost (h : r≤n) (p : 0<r) :
    chainCharge n r≤1000000*(n*n)*r := by
  have pos : 0<n := by omega
  have := (cells pos pos pos (Nat.le_refl _) h).2.2.1
  have := sq_pos pos
  have : n*n≤n*n*r := by simpa using Nat.mul_le_mul_left (n*n) p
  unfold chainCharge
  generalize n*n=q at *
  have e : 4+r+(r+2)*(2+saveCharge)=49*r+100 := by
    change 4+r+(r+2)*48=_
    omega
  rw [e,Nat.mul_comm (36*q) 3, ← Nat.mul_assoc 3 36, Nat.mul_add (3*36*q),
      ← Nat.mul_assoc _ 49, Nat.mul_comm _ 49, ← Nat.mul_assoc 49]
  unfold advanceCharge
  simp only [Nat.mul_assoc,Nat.mul_comm q 100] at *
  omega
#print axioms chain_cost
end Scan
end P2775Temporal
