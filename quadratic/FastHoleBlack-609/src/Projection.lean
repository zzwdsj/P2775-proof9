import Kernel

namespace Audit.Projection
open Audit

def Convex (G : Int → Int) : Prop :=
  ∀ a b, a ≤ b → G (a+1) - G a ≤ G (b+1) - G b

def cost (G W : Int → Int) (s : Int) (r : Nat) : Int :=
  G (s - r) + W r

def DConvex (f : Nat → Int) : Prop :=
  ∀ a b, a ≤ b → f (a+1) - f a ≤ f (b+1) - f b

theorem combined {G W : Int → Int} (cg : Convex G) (cw : Convex W) (s : Int) :
    DConvex (cost G W s) := by
  intro a b le
  have hg := cg (s-b-1) (s-a-1) (by omega)
  have hw := cw a b (by omega)
  rw [Int.sub_add_cancel,Int.sub_add_cancel] at hg
  unfold cost
  rw [show ((a+1:Nat):Int) = (a:Int)+1 by omega,
      show ((b+1:Nat):Int) = (b:Int)+1 by omega]
  rw [show s - (↑a + 1) = s - ↑a - 1 by omega,
      show s - (↑b + 1) = s - ↑b - 1 by omega]
  omega

-- q is the old-first merge count. A strict comparison with q-1 is
-- necessary only for the maximum-back tie contract.
def Earliest (f : Nat → Int) (w q : Nat) : Prop :=
  q ≤ w ∧ (∀ r, r ≤ w → f q ≤ f r) ∧ (∀ r, r < q → f q < f r)

theorem descend {f : Nat → Int} {q w : Nat} (h : DConvex f) (e : Earliest f w q)
    {r v : Nat} (rv : r < v) (vq : v ≤ q) : f v < f r := by
  have hq : f q < f (q-1) := e.2.2 _ (by omega)
  have step : ∀ t, t < q → f (t+1) < f t := by
    intro t lt
    have D := h t (q-1) (by omega)
    rw [show q-1+1=q by omega] at D
    omega
  induction v with
  | zero => omega
  | succ v ih =>
    have := step v (by omega)
    by_cases eq : r = v
    · subst r
      assumption
    · have := ih (by omega) (by omega)
      omega

theorem cap {f : Nat → Int} {q w v : Nat} (h : DConvex f) (e : Earliest f w q)
    (vw : v ≤ w) : Earliest f v (min q v) := by
  by_cases qv : q ≤ v
  · rw [Nat.min_eq_left qv]
    exact ⟨qv,fun r hr => e.2.1 r (Nat.le_trans hr vw),e.2.2⟩
  · rw [Nat.min_eq_right (by omega : v ≤ q)]
    refine ⟨Nat.le_refl _, ?_, fun _ hr => descend h e hr (by omega)⟩
    intro r hr
    by_cases eq : r = v
    · subst r
      omega
    · have := descend h e (r := r) (v := v) (by omega) (by omega)
      omega

-- The count supplied by a complete old-first merge is the sole rank premise.
-- The result returns both the minimum and the largest optimal back-shift.
theorem project {G W : Int → Int} (cg : Convex G) (cw : Convex W)
    (s : Int) {q w v : Nat} (merge : Earliest (cost G W s) w q) (vw : v ≤ w)
    (U : Int) (hu : U = cost G W s q) :
    let out := if q ≥ v then G (s-v) else U - W v
    let back := if q ≥ v then 0 else v-q
    out = cost G W s (v-back) - W v ∧
    ∀ j, j ≤ v → out ≤ cost G W s (v-j) - W v ∧
      (out = cost G W s (v-j) - W v → j ≤ back) := by
  have z := cap (combined cg cw s) merge vw
  have aux : ∀ j, j ≤ v →
      cost G W s (min q v) - W v ≤ cost G W s (v-j) - W v ∧
      (cost G W s (min q v) - W v = cost G W s (v-j) - W v → j ≤ v - min q v) := by
    intro j hj
    have := z.2.1 (v-j) (by omega)
    constructor
    · omega
    · intro eq
      by_cases a : v-j < min q v
      · have := z.2.2 _ a
        omega
      · omega
  dsimp only
  split
  next h =>
    rw [Nat.min_eq_right h] at aux
    simp only [Nat.sub_zero,Nat.sub_self] at *
    have key : cost G W s v - W v = G (s-v) := by unfold cost; omega
    rw [key] at aux
    exact ⟨key.symm,aux⟩
  next h =>
    rw [Nat.min_eq_left (by omega : q ≤ v)] at aux
    rw [hu,show v - (v-q) = q by omega]
    exact ⟨rfl,aux⟩

-- Path-level fee identity after projection. Variables are arbitrary integers.
theorem fee (c F d k u j G Wv Wremain paid : Int) :
    c + d*(k+(u-j)) + F + G + paid + d*j - (Wv-Wremain)
      = (c+G+Wremain-Wv) + d*(k+u) + F + paid := by
  rw [Int.mul_add d k (u-j), Int.mul_sub d u j, Int.mul_add d k u]
  omega

-- Difference in the column direction is nonincreasing under larger shifts.
theorem telescoping {G : Int → Int} (cg : Convex G) {a b : Int} (le : a ≤ b)
    (gap : Nat) : G (a+gap) - G a ≤ G (b+gap) - G b := by
  induction gap with
  | zero => simp
  | succ d ih =>
    have := cg (a+d) (b+d) (by omega)
    rw [show a + (↑(d+1):Int) = a+d+1 by omega,
        show b + (↑(d+1):Int) = b+d+1 by omega]
    omega

theorem common_kernel {G : Int → Int} (cg : Convex G) (x shift base : Nat → Int)
    (sx : ∀ i r, i ≤ r → x i ≤ x r) (ss : ∀ j k, j ≤ k → shift j ≤ shift k) :
    Monge (fun i j => base j + G (x i - shift j)) := by
  intro i r j k ir jk
  dsimp only
  have xs := sx i r ir
  have js := ss j k jk
  let d := (shift k - shift j).toNat
  have h := telescoping cg (a := x i - shift k) (b := x r - shift k) (by omega) d
  have e : (d:Int) = shift k - shift j := by unfold d; omega
  rw [show x i - shift k + d = x i - shift j by omega,
      show x r - shift k + d = x r - shift j by omega] at h
  omega

#print axioms combined
#print axioms descend
#print axioms cap
#print axioms project
#print axioms fee
#print axioms telescoping
#print axioms common_kernel
end Audit.Projection
