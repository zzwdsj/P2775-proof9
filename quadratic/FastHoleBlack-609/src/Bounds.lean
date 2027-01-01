import Kernel
namespace Audit.Bounds
open Audit

-- Big four-threshold calls. Each comparison invokes value twice.
theorem probes {r c cmp scans cmpT scansT start stop pushes : Nat}
    (a : Trace r c cmp scans) (b : Trace c r cmpT scansT)
    (q : pushes ≤ 4*c) (l : start ≤ 10*r+pushes) (h : stop ≤ 10*r+pushes) :
    2*(cmp+cmpT)+r+c+start+stop ≤ 37*r+25*c := by
  have := linear a
  have := linear b
  omega

-- Every other scale has a factor >= 4. Integer ceil-sqrt arithmetic.
theorem twice {n k K b B : Nat} (scale : 4*k ≤ K)
    (lo : (b-1)*(b-1) < n*k) (hi : n*K ≤ B*B) : 2*b ≤ B+2 := by
  have top := Nat.mul_le_mul_left n scale
  rw [Nat.mul_left_comm n 4 k] at top
  by_cases small : 2*(b-1) ≤ B
  · omega
  · have le : B ≤ (b-1)+(b-1) := by omega
    have sq := Nat.mul_le_mul le le
    simp only [Nat.add_mul,Nat.mul_add] at sq
    omega

-- A parity subsequence ends at scale K with budget B.
inductive Series (n : Nat) : Nat → Nat → Nat → Nat → Prop
  | one (k b : Nat) : Series n k b 1 b
  | grow {k b K B len total : Nat} (prior : Series n k b len total)
      (scale : 4*k ≤ K) (lo : (b-1)*(b-1) < n*k) (hi : n*K ≤ B*B) :
      Series n K B (len+1) (total+B)

theorem series_sum {n k b len total : Nat} (s : Series n k b len total) :
    total ≤ 2*b+2*len := by
  induction s with
  | one => omega
  | grow p a l h ih =>
    have := twice a l h
    omega

theorem all_scales {n k b l t K B L T : Nat}
    (even : Series n k b l t) (odd : Series n K B L T)
    (last : b ≤ n) (last' : B ≤ n) (lengths : l+L ≤ n) :
    t+T ≤ 6*n := by
  have := series_sum even
  have := series_sum odd
  omega

-- At most two charges per unit, then cancel the (positive) budget.
theorem artificial {A B n K : Nat} (pos : 0 < B)
    (charge : A*B ≤ 2*n) (square : n*K ≤ B*B) : A*K ≤ 2*B := by
  have h : A*K*B ≤ 2*B*B := by
    calc
      A*K*B = A*B*K := Nat.mul_right_comm A K B
      _ ≤ 2*n*K := Nat.mul_le_mul_right K charge
      _ = 2*(n*K) := Nat.mul_assoc 2 n K
      _ ≤ 2*(B*B) := Nat.mul_le_mul_left _ square
      _ = 2*B*B := (Nat.mul_assoc 2 B B).symm
  exact Nat.le_of_mul_le_mul_right h pos

-- Accounting for the actual ask construction. V is the sum of six-window
-- lengths over interior cuts, so this bound does not assume one query per cut.
theorem per_segment {n R m ends low virt V nonempty : Nat}
    (cap : m ≤ 9*(n+1)) (cuts : R ≤ n) (tail : ends ≤ n)
    (exact : low ≤ 32*(R-1)) (windows : virt ≤ V)
    (calls : nonempty ≤ 39) :
    ends+low+virt+nonempty*m ≤ 384*n+351+V := by
  have h := Nat.mul_le_mul_right m calls
  omega

#print axioms probes
#print axioms twice
#print axioms series_sum
#print axioms all_scales
#print axioms artificial
#print axioms per_segment
end Audit.Bounds
