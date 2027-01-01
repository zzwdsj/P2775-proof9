import FrontierRow
namespace Rows
open Bridge Round2

def count (a : Vec) (k : Int) := (a.filter (fun x => decide (x ≤ k))).length

theorem count_le (a : Vec) (k : Int) : count a k ≤ a.length := List.length_filter_le _ _

theorem count_append (a b : Vec) (k : Int) :
    count (a++b) k = count a k + count b k := by simp [count,List.filter_append]

theorem count_perm {a b : Vec} (h : a.Perm b) (k : Int) : count a k = count b k :=
  (h.filter _).length_eq

theorem count_iff {a : Vec} (sa : Sorted a) (k : Int) (i : Nat) (hi : i < a.length) :
    item a i ≤ k ↔ i < count a k := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have tail : Sorted xs := by
      intro i j le b
      simpa [item] using sa (i+1) (j+1) (by omega) (by simpa)
    have first : ∀ j, j < (x::xs).length → x ≤ item (x::xs) j := by
      intro j hj
      simpa [item] using sa 0 j (Nat.zero_le _) hj
    by_cases h : x ≤ k
    · have eq : count (x::xs) k = count xs k + 1 := by simp [count,h]
      rw [eq]
      cases i with
      | zero => simp [item,h]
      | succ i => simpa [item] using ih tail i (by simpa using hi)
    · have e : ((x::xs).filter (fun t => decide (t ≤ k))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
        have z := first j hj
        simp only [item,List.getElem?_eq_getElem hj,Option.getD_some] at z
        simp only [decide_eq_true_eq]
        omega
      have := first i hi
      rw [count,e,List.length_nil]
      omega

def delta (f : Int → Int) (i : Int) := f (i+1)-f i

variable {a : Vec} {o : Int} {P : Int → Int}
theorem price_delta (e : Represents P a o) (h : Source a o) (i : Int) :
    delta (price P a.length) i =
      if i < 0 then -slope else if i < a.length then item a i.toNat-o else slope := by
  unfold delta price
  rw [ext_slope (kernel e h).1]
  split
  · rfl
  · split
    · exact increment e (by omega) (by omega)
    · rfl

theorem price_range (e : Represents P a o) (h : Source a o) (i : Int) :
    -slope ≤ delta (price P a.length) i ∧ delta (price P a.length) i ≤ slope := by
  rw [price_delta e h]
  split
  · unfold slope;omega
  · split
    · have := h.range i.toNat (by omega)
      unfold slope; omega
    · unfold slope;omega

theorem price_cut (e : Represents P a o) (h : Source a o)
    {k : Int} (lo : -slope ≤ k) (hi : k < slope) (i : Int) :
    delta (price P a.length) i ≤ k ↔ i < (count a (k+o) : Int) := by
  rw [price_delta e h]
  split
  · omega
  · split
    · have := count_iff h.sorted (k+o) i.toNat (by omega)
      omega
    · have := count_le a (k+o);omega

theorem finite_cut (e : Represents P a o) (h : Source a o)
    (k : Int) {i : Nat} (hi : i < a.length) :
    P (i+1 : Nat)-P i ≤ k ↔ i < count a (k+o) := by
  rw [show (↑(i+1):Int)=↑i+1 by omega,increment e (by omega : 0 ≤ (i:Int)) (by omega),
    show (↑i:Int).toNat=i by omega]
  have := count_iff h.sorted (k+o) i hi
  omega

#print axioms count_le
#print axioms count_append
#print axioms count_perm
#print axioms count_iff
#print axioms price_delta
#print axioms price_range
#print axioms price_cut
#print axioms finite_cut
end Rows
