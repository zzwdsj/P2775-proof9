import Smawk
import Projection
namespace Round2
open Audit Audit.Projection

-- AF.cpp 121-124, 508-509. max(z-t,t-z) is the integer absolute distance.
def clip (l u t : Int) : Int := min u (max l t)
def extend (P : Int → Int) (l u R t : Int) : Int :=
  let z := clip l u t
  P z + R * max (z-t) (t-z)

structure KernelOn (P : Int → Int) (l u R : Int) : Prop where
  range : l ≤ u
  pos : 0 ≤ R
  bound : ∀ t, l ≤ t → t < u → -R ≤ P (t+1)-P t ∧ P (t+1)-P t ≤ R
  increasing : ∀ x y, l ≤ x → x ≤ y → y < u → P (x+1)-P x ≤ P (y+1)-P y

variable {P : Int → Int} {l u R t : Int}

theorem ext_inside (a : l ≤ t) (b : t ≤ u) : extend P l u R t = P t := by
  have eq : clip l u t = t := by unfold clip; omega
  simp [extend,eq]

theorem ext_low (lu : l ≤ u) (a : t ≤ l) : extend P l u R t = P l + R*(l-t) := by
  have eq : clip l u t = l := by unfold clip; omega
  unfold extend
  simp only [eq]
  rw [show max (l-t) (t-l) = l-t by omega]

theorem ext_high (_lu : l ≤ u) (a : u ≤ t) : extend P l u R t = P u + R*(t-u) := by
  have eq : clip l u t = u := by unfold clip; omega
  unfold extend
  simp only [eq]
  rw [show max (u-t) (t-u) = t-u by omega]

theorem ext_slope (k : KernelOn P l u R) (x : Int) :
    extend P l u R (x+1) - extend P l u R x =
      if x < l then -R else if x < u then P (x+1)-P x else R := by
  split
  next lt =>
    rw [ext_low k.range (by omega : x+1 ≤ l),ext_low k.range (by omega : x ≤ l),
        show l-(x+1)=l-x-1 by omega,Int.mul_sub, Int.mul_one]
    omega
  next ge =>
    split
    next lt =>
      rw [ext_inside (by omega : l ≤ x+1) (by omega : x+1 ≤ u),
          ext_inside (by omega : l ≤ x) (by omega : x ≤ u)]
    next hi =>
      rw [ext_high k.range (by omega : u ≤ x+1),ext_high k.range (by omega : u ≤ x),
          show x+1-u=x-u+1 by omega,Int.mul_add, Int.mul_one]
      omega

theorem ext_convex (k : KernelOn P l u R) : Convex (extend P l u R) := by
  intro x y xy
  rw [ext_slope k,ext_slope k]
  have := k.pos
  have := k.range
  have := k.bound x
  have := k.bound y
  have := k.increasing x y
  by_cases xl : x < l
  · rw [if_pos xl]
    split
    · omega
    · split
      · have := k.bound y (by omega) (by omega)
        omega
      · omega
  · rw [if_neg xl,if_neg (by omega : ¬y < l)]
    by_cases yu : y < u
    · rw [if_pos yu,if_pos (by omega : x < u)]
      exact k.increasing x y (by omega) xy yu
    · rw [if_neg yu]
      split
      · exact (k.bound x (by omega) (by omega)).2
      · omega

def batch (P : Int → Int) (l u R : Int) (x shift base : Nat → Int) : Matrix :=
  fun i j => base j + extend P l u R (x i - shift j)

theorem batch_monge (k : KernelOn P l u R) {x shift base : Nat → Int}
    (sx : ∀ i j, i ≤ j → x i ≤ x j) (ss : ∀ i j, i ≤ j → shift i ≤ shift j) :
    Monge (batch P l u R x shift base) :=
  common_kernel (ext_convex k) x shift base sx ss

def Legal (l u : Int) (x shift : Nat → Int) (i j : Nat) : Prop :=
  l ≤ x i - shift j ∧ x i - shift j ≤ u

def send (l u : Int) (x shift : Nat → Int) (i j : Nat) : Option Nat :=
  if l ≤ x i - shift j ∧ x i - shift j ≤ u then some j else none

-- A uniform bound is only needed on the actual finite prefix, including
-- endpoints. No property at all is imposed on P outside the interval.
structure Span (P : Int → Int) (l u R : Int) (base : Nat → Int) (m : Nat) : Prop where
  sep : ∀ j k, j < m → k < m → ∀ a b, l ≤ a → a ≤ u → l ≤ b → b ≤ u →
    base j + P a + 3 < base k + P b + R

theorem invalid_gap (k : KernelOn P l u R) {x shift base : Nat → Int} {i j b m : Nat}
    (span : Span P l u R base m) (hj : j < m) (hb : b < m)
    (ok : Legal l u x shift i j) (bad : ¬Legal l u x shift i b) :
    batch P l u R x shift base i j + 3 < batch P l u R x shift base i b := by
  let t := x i - shift b
  let z := clip l u t
  have lu := k.range
  have zl : l ≤ z := by unfold z clip; omega
  have zu : z ≤ u := by unfold z clip; omega
  have s := span.sep j b hj hb _ _ ok.1 ok.2 zl zu
  have dist : 1 ≤ max (z-t) (t-z) := by
    unfold Legal at bad
    unfold t at *
    omega
  have lower := Int.mul_le_mul_of_nonneg_left dist k.pos
  rw [Int.mul_one] at lower
  unfold batch
  rw [ext_inside ok.1 ok.2]
  change base j + P (x i - shift j) + 3 < base b + (P z + R * max (z-t) (t-z))
  omega

theorem band_send (k : KernelOn P l u R) {x shift base : Nat → Int} {i j b m : Nat}
    (span : Span P l u R base m) (hj : j < m) (hb : b < m)
    (ok : Legal l u x shift i j)
    (near : batch P l u R x shift base i b ≤ batch P l u R x shift base i j + 3) :
    send l u x shift i b = some b := by
  by_cases good : Legal l u x shift i b
  · exact if_pos good
  · have := invalid_gap k span hj hb ok good
    omega

theorem rect_of_monge {A : Matrix} (a : Monge A) (n m : Nat) : RectTM A n m := by
  intro i r j k le _ lt _ h
  exact tm_of_monge a i r j k le lt h

theorem filtered_min (k : KernelOn P l u R) {x shift base : Nat → Int} {i n m b : Nat}
    (sx : ∀ i j, i ≤ j → x i ≤ x j) (ss : ∀ i j, i ≤ j → shift i ≤ shift j)
    (span : Span P l u R base m) (hm : 0 < m)
    (out : (minima (batch P l u R x shift base) n m).out[i]? = some b) :
    (send l u x shift i b = none ↔ ¬∃ j, j < m ∧ Legal l u x shift i j) ∧
    ((∃ j, j < m ∧ Legal l u x shift i j) →
      Left (fun r j => base j + P (x r - shift j))
        (fun j => j < m ∧ Legal l u x shift i j) i b) := by
  have best := (minima_ok (rect_of_monge (batch_monge k sx ss) n m) hm).1.row i b out
  rw [Nat.zero_add] at best
  have hb : b < m := best.1
  have eq : (∃ j, j < m ∧ Legal l u x shift i j) → Legal l u x shift i b := by
    rintro ⟨j,hj,ok⟩
    by_cases good : Legal l u x shift i b
    · exact good
    · have := invalid_gap k span hj hb ok good
      have := (best.2 _ hj).1
      omega
  constructor
  · constructor
    · intro no ex
      have yes : send l u x shift i b = some b := if_pos (eq ex)
      rw [yes] at no
      contradiction
    · intro none
      exact if_neg (fun h => none ⟨b,hb,h⟩)
  · intro ex
    have ok := eq ex
    refine ⟨⟨hb,ok⟩,?_⟩
    intro j hj
    have a := best.2 j hj.1
    unfold batch at a
    rw [ext_inside ok.1 ok.2,ext_inside hj.2.1 hj.2.2] at a
    exact a

#print axioms ext_inside
#print axioms ext_low
#print axioms ext_high
#print axioms ext_slope
#print axioms ext_convex
#print axioms batch_monge
#print axioms invalid_gap
#print axioms band_send
#print axioms rect_of_monge
#print axioms filtered_min
end Round2
