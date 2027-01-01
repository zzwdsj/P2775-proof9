import Extension
namespace Round2
open Audit

-- AF.cpp 71-83. Cache row minima and bottom residuals, so a residual
-- probe reads exactly one entry of the original cost matrix.
def tab (n : Nat) (f : Nat → Int) : Nat → Int :=
  let a := ((List.range n).map f).toArray
  fun i => a[i]?.getD 0

theorem tab_eq {i n : Nat} (lt : i < n) (f : Nat → Int) : tab n f i = f i := by
  simp [tab,List.getElem?_eq_getElem,lt]

def cache (A : Matrix) (n : Nat) (xs : Cols) : Nat → Int :=
  let a := xs.toArray
  tab n (fun i => A i (a[i]?.getD 0))

theorem cache_at (A : Matrix) {n i w : Nat} {xs : Cols} (hi : i < n)
    (eq : xs[i]? = some w) : cache A n xs i = A i w := by
  unfold cache
  rw [tab_eq hi]
  simp [eq]

structure Tables where
  arg : Run
  bottom : Run
  lo : Nat → Int
  D : Matrix
  h : Nat → Int

def prepare (A : Matrix) (n m : Nat) : Tables :=
  let a := minima A n m
  let lo := cache A n a.out
  let t := normT A lo
  let b := minima t m n
  ⟨a,b,lo,fun i j => t j i,cache t m b.out⟩

structure TableSpec (A : Matrix) (n m : Nat) (t : Tables) : Prop where
  first : Answers A (fun j => j < m) 0 n t.arg.out
  second : Answers (normT A t.lo) (fun i => i < n) 0 m t.bottom.out
  tr : Trace n m t.arg.cmp t.arg.scans
  trT : Trace m n t.bottom.cmp t.bottom.scans
  diff : ∀ i j, t.D i j = A i j - t.lo i
  monge : Monge t.D
  row : ∀ i, i < n → (∃ j, j < m ∧ t.D i j = 0) ∧ (∀ j, j < m → 0 ≤ t.D i j)
  col : ∀ j, j < m → (∃ i, i < n ∧ t.D i j = t.h j) ∧ (∀ i, i < n → t.h j ≤ t.D i j)

theorem prepare_ok {A : Matrix} {n m : Nat} (a : Monge A) (hn : 0 < n) (hm : 0 < m) :
    TableSpec A n m (prepare A n m) := by
  obtain ⟨ar,tr⟩ := minima_ok (rect_of_monge a n m) hm
  let lo := cache A n (minima A n m).out
  let B := normT A lo
  have mon : Monge B := norm_transpose a lo
  obtain ⟨br,trT⟩ := minima_ok (rect_of_monge mon m n) hn
  refine ⟨ar,br,tr,trT,fun _ _ => rfl,?_,?_,?_⟩
  · intro i r j k h s
    have := mon j k i r s h
    change B j i + B k r ≤ B k i + B j r
    omega
  · intro i hi
    obtain ⟨w,eq,b⟩ := answer_at ar hi
    rw [Nat.zero_add] at b
    have v : lo i = A i w := cache_at A hi eq
    refine ⟨⟨w,b.1,?_⟩,?_⟩
    · change A i w - lo i = 0
      omega
    · intro j hj
      change 0 ≤ A i j - lo i
      have := (b.2 j hj).1
      omega
  · intro j hj
    obtain ⟨w,eq,b⟩ := answer_at br hj
    rw [Nat.zero_add] at b
    have v : (prepare A n m).h j = B j w := cache_at B hj eq
    refine ⟨⟨w,b.1,v.symm⟩,?_⟩
    intro i hi
    rw [v]
    exact (b.2 i hi).1

theorem four_probes {A : Matrix} {n m start stop pushes : Nat} {t : Tables}
    (s : TableSpec A n m t) (q : pushes ≤ 4*m) (l : start ≤ 10*n+pushes)
    (r : stop ≤ 10*n+pushes) :
    2*(t.arg.cmp+t.bottom.cmp)+n+m+start+stop ≤ 37*n+25*m :=
  Bounds.probes s.tr s.trT q l r

theorem single_priority {A : Matrix} {n m i w : Nat} (h : RectTM A n m) (hm : 0 < m)
    (p : Nat → Int) (flat : ∀ j k, j < m → k < m → p j = p k)
    (out : (minima A n m).out[i]? = some w) :
    Left A (fun j => j < m) i w ∧ ∀ j, j < m → A i j ≤ A i w → p j ≤ p w := by
  have b := (minima_ok h hm).1.row i w out
  rw [Nat.zero_add] at b
  exact ⟨b,fun j hj _ => by have := flat j w hj b.1; omega⟩

#print axioms tab_eq
#print axioms cache_at
#print axioms prepare_ok
#print axioms four_probes
#print axioms single_priority
end Round2
