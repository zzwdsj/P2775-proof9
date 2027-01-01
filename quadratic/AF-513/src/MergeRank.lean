import Price
namespace Bridge
open Audit.Projection Round2

theorem local_min {f : Nat → Int} {q w : Nat} (cv : DConvex f) (cap : q ≤ w)
    (left : 0 < q → f q < f (q-1)) (right : q < w → f q ≤ f (q+1)) :
    Earliest f w q := by
  have before : ∀ t, t < q → f q < f t := by
    intro t lt
    have z := left (by omega)
    have step : ∀ a, a < q → f (a+1) < f a := by
      intro a ha
      have := cv a (q-1) (by omega)
      rw [show q-1+1=q by omega] at this
      omega
    have aux : ∀ k, t < k → k ≤ q → f k < f t := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro h le
        have := step k (by omega)
        by_cases e : k=t
        · subst k; assumption
        · have := ih (by omega) (by omega); omega
    exact aux q lt (Nat.le_refl _)
  refine ⟨cap,?_,before⟩
  intro r hr
  by_cases h : r < q
  · exact Int.le_of_lt (before r h)
  induction r with
  | zero =>
    have : q=0 := by omega
    subst q; omega
  | succ r ih =>
    by_cases e : q=r+1
    · subst q; omega
    have := ih (by omega) (by omega)
    have := cv q r (by omega)
    have := right (by omega)
    omega

-- At the clamped rank z the two frontier comparisons encode old-first ties.
-- Only the two adjacent splits are checked, using real finite prefixes.
structure Frontier (r : Req) (z : Int) (q : Nat) : Prop where
  cap : q ≤ r.w
  low : 0 ≤ z-q
  high : z-q ≤ r.g
  sum : r.U z = r.G (z-q) + r.W q
  left : 0 < q → z-q < r.g →
    r.W q - r.W (q-1 : Nat) < r.G (z-q+1) - r.G (z-q)
  right : q < r.w → 0 < z-q →
    r.G (z-q) - r.G (z-q-1) ≤ r.W (q+1 : Nat) - r.W q

theorem merge_rank {r : Req} (gc : KernelOn r.G 0 r.g slope) (wc : KernelOn r.W 0 r.w slope)
    (word : ∀ i : Int, 0 ≤ i → i ≤ r.w → Word (r.W i))
    (front : ∀ z : Int, 0 ≤ z → z ≤ (r.g+r.w : Nat) → Frontier r z (r.cnt z)) (x : State) :
    Earliest (cost (price r.G r.g) (price r.W r.w) (s r x)) r.w (rank r x) ∧
    price r.U (r.g+r.w) (s r x) =
      cost (price r.G r.g) (price r.W r.w) (s r x) (rank r x) := by
  let y := s r x
  let z := clip 0 (r.g+r.w : Nat) y
  let q := rank r x
  have b : Frontier r z q := front z (by unfold z clip;omega) (by unfold z clip;omega)
  have lo := b.low
  have hi := b.high
  have cap := b.cap
  have eq : clip 0 r.g (y-q) = z-q := by unfold clip; unfold z clip at *; omega
  have wp : ∀ i : Nat, i ≤ r.w → price r.W r.w i = r.W i :=
    fun _ _ => ext_inside (by omega) (by omega)
  have wq := word q (by omega) (by omega)
  change Earliest (cost (price r.G r.g) (price r.W r.w) y) r.w q ∧
    price r.U (r.g+r.w) y = cost (price r.G r.g) (price r.W r.w) y q
  constructor
  · apply local_min (f := cost (price r.G r.g) (price r.W r.w) y)
      (combined (ext_convex gc) (ext_convex wc) y) cap
    · intro pos
      have w := word (q-1 : Nat) (by omega) (by omega)
      unfold Word at w wq
      unfold cost
      rw [wp q cap,wp (q-1) (by omega),show y-↑(q-1)=y-q+1 by omega]
      have h := ext_slope gc (y-q)
      change price r.G r.g (y-q+1)-price r.G r.g (y-q) = _ at h
      have low : 0 ≤ y-q := by unfold z clip at *; omega
      rw [if_neg (by omega : ¬y-q < 0)] at h
      by_cases t : y-q < r.g
      · have u : y=z := by unfold z clip at *;omega
        rw [if_pos t] at h
        have := b.left pos (by omega)
        rw [← u] at this
        omega
      · rw [if_neg t] at h
        unfold slope at h; omega
    · intro lt
      have w := word (q+1 : Nat) (by omega) (by omega)
      unfold Word at w wq
      unfold cost
      rw [wp q cap,wp (q+1) (by omega),show y-↑(q+1)=y-q-1 by omega]
      have h := ext_slope gc (y-q-1)
      rw [Int.sub_add_cancel] at h
      change price r.G r.g (y-q)-price r.G r.g (y-q-1) = _ at h
      by_cases t : y-q-1 < 0
      · rw [if_pos t] at h
        unfold slope at h; omega
      · have u : y=z := by unfold z clip at *;omega
        rw [if_neg t,if_pos (by omega : y-q-1 < r.g)] at h
        have := b.right lt (by omega)
        rw [← u] at this
        omega
  · unfold cost
    rw [wp q cap]
    change r.U z + slope * max (z-y) (y-z) = extend r.G 0 r.g slope (y-q) + r.W q
    unfold extend
    rw [eq,b.sum]
    dsimp only
    unfold slope
    omega

#print axioms local_min
#print axioms merge_rank
end Bridge
