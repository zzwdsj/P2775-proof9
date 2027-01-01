import Threshold
namespace Rows
open Bridge

-- Number of coordinates through which a unit price at most k is available.
def reach (r : Row) (k : Int) : Int :=
  offset r + count r.past (k+r.origin) + (min (limit r) (count r.next (k+r.origin)) : Nat)

theorem same_q (r : Row) (t : Int) (q : Nat) :
    score r (t+1) q - score r t q =
    delta (price (req r).G r.past.length) (amountG r t q) := by
  unfold score delta
  rw [show amountG r (t+1) q = amountG r t q+1 by unfold amountG;omega]
  omega

theorem next_q (r : Row) (t : Int) (q : Nat) :
    score r (t+1) (q+1) - score r t q = (req r).W (q+1 : Nat) - (req r).W q := by
  unfold score
  rw [show amountG r (t+1) (q+1) = amountG r t q by unfold amountG;omega]
  omega

variable {r : Row}
theorem total_range (h : Good r) (t : Int) :
    -slope ≤ delta (total r) t ∧ delta (total r) t ≤ slope := by
  constructor
  · obtain ⟨q,le,e⟩ := (minimize h (t+1)).1
    have low := (price_range (represents h).1 h.old (amountG r t q)).1
    rw [← same_q] at low
    have := (minimize h t).2 q le
    unfold delta;omega
  · obtain ⟨q,le,e⟩ := (minimize h t).1
    have high := (price_range (represents h).1 h.old (amountG r t q)).2
    rw [← same_q] at high
    have := (minimize h (t+1)).2 q le
    unfold delta;omega

-- The clipped convolution has the merged order statistics, also on both tails.
theorem total_cut (h : Good r) {k : Int} (lo : -slope ≤ k) (hi : k < slope) (t : Int) :
    delta (total r) t ≤ k ↔ t < reach r k := by
  have cap : limit r ≤ r.next.length := (quota h).2
  have g : ∀ q, score r (t+1) q - score r t q ≤ k ↔
      t-offset r-q < (count r.past (k+r.origin) : Int) := by
    intro q
    rw [same_q]
    exact price_cut (represents h).1 h.old lo hi _
  have w : ∀ q, q < limit r → (score r (t+1) (q+1) - score r t q ≤ k ↔
      q < count r.next (k+r.origin)) := by
    intro q bound
    rw [next_q]
    exact finite_cut (represents h).2 h.new k (by omega)
  unfold reach delta
  constructor
  · intro near
    obtain ⟨q,le,e⟩ := (minimize h (t+1)).1
    have := (minimize h t).2 q le
    have c := (g q).mp (by omega)
    by_cases good : q ≤ count r.next (k+r.origin)
    · omega
    · have z := (minimize h t).2 (q-1) (by omega)
      have u := w (q-1) (by omega)
      rw [show q-1+1=q by omega] at u
      omega
  · intro lt
    obtain ⟨q,le,e⟩ := (minimize h t).1
    by_cases ok : t-offset r-q < (count r.past (k+r.origin) : Int)
    · have := (g q).mpr ok
      have := (minimize h (t+1)).2 q le
      omega
    · have := (w q (by omega)).mpr (by omega)
      have := (minimize h (t+1)).2 (q+1) (by omega)
      omega

def Dominates (r s : Row) := ∀ k, reach r k ≤ reach s k

theorem delta_le {s : Row} (a : Good r) (b : Good s) (h : Dominates r s) (t : Int) :
    delta (total s) t ≤ delta (total r) t := by
  obtain ⟨lo,hi⟩ := total_range a t
  by_cases lt : delta (total r) t < slope
  · have p := (total_cut a lo lt t).mp (Int.le_refl _)
    exact (total_cut b lo lt t).mpr (Int.lt_of_lt_of_le p (h _))
  · have := total_range b t
    omega

theorem gap_le {s : Row} (a : Good r) (b : Good s) (h : Dominates r s)
    (t : Int) (n : Nat) :
    total s (t+n)-total s t ≤ total r (t+n)-total r t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have z := delta_le a b h (t+n)
    unfold delta at z
    rw [show t+↑(n+1)=t+n+1 by omega]
    omega

theorem adjacent {s : Row} (a : Good r) (b : Good s) (h : Dominates r s)
    (x y : State) (le : x.b ≤ y.b) :
    value (req s) y - value (req s) x ≤ value (req r) y - value (req r) x := by
  have z := gap_le a b h x.b (y.b-x.b).toNat
  rw [show x.b + ↑(y.b-x.b).toNat=y.b by omega] at z
  simp only [total_eq]
  omega

#print axioms same_q
#print axioms next_q
#print axioms total_range
#print axioms total_cut
#print axioms delta_le
#print axioms gap_le
#print axioms adjacent
end Rows
