import Std

/- Indices are ranks in an increasing submatrix. Its entries are finite.
   No lower bound on costs is needed. -/
namespace Audit
abbrev Matrix := Nat → Nat → Int
def Monge (A : Matrix) : Prop :=
  ∀ i r j k, i ≤ r → j ≤ k → A i j + A r k ≤ A i k + A r j
def TM (A : Matrix) : Prop :=
  ∀ i r j k, i ≤ r → j < k → A i k < A i j → A r k < A r j
def Left (A : Matrix) (C : Nat → Prop) (i j : Nat) : Prop :=
  C j ∧ ∀ k, C k → A i j ≤ A i k ∧ (k < j → A i j < A i k)

variable {A : Matrix} {C : Nat → Prop} {i r j k : Nat}
theorem tm_of_monge (h : Monge A) : TM A := by
  intro a b x y hab hxy hs
  have := h a b x y hab (Nat.le_of_lt hxy)
  omega

theorem left_mono (h : TM A) (hir : i ≤ r) (x : Left A C i j) (y : Left A C r k) :
    j ≤ k := by
  by_cases hj : k < j
  · have := (y.2 j x.1).1
    have := h i r k j hir hj ((x.2 k y.1).2 hj)
    omega
  · omega

-- L31 popped j loses strictly to the newer k from rank p onwards.
-- Before p, predecessor u was no worse when j entered the stack.
theorem pop_safe (h : TM A) {u p : Nat} (cu : C u) (ck : C k)
    (uj : u < j) (jk : j < k) (old : A (p-1) u ≤ A (p-1) j)
    (win : A p k < A p j) : ¬ Left A C i j := by
  intro x
  by_cases e : p ≤ i
  · have := (x.2 k ck).1
    have := h p i j k e jk win
    omega
  · have := h i (p-1) u j (by omega) uj ((x.2 u cu).2 uj)
    omega

theorem pop_zero (h : TM A) (ck : C k) (jk : j < k) (win : A 0 k < A 0 j) :
    ¬ Left A C i j := by
  intro x
  have := (x.2 k ck).1
  have := h 0 i j k (Nat.zero_le _) jk win
  omega

theorem full_safe (h : TM A) (last : i ≤ r) (cj : C j) (jk : j < k)
    (old : A r j ≤ A r k) : ¬ Left A C i k := by
  intro x
  have := h i r j k last jk ((x.2 j cj).2 jk)
  omega

theorem restrict_left {D : Nat → Prop} (sub : ∀ x, D x → C x)
    (x : Left A C i j) (keep : D j) : Left A D i j :=
  ⟨keep, fun y xy => x.2 y (sub y xy)⟩

-- Every odd-row solution must also bracket the missing even-row solution.
theorem interpolate (h : TM A) {t l u : Nat} (hi : i ≤ r) (ht : r ≤ t)
    (x : Left A C i l) (y : Left A C r j) (z : Left A C t u) :
    Left A (fun c => C c ∧ l ≤ c ∧ c ≤ u) r j :=
  restrict_left (fun _ hc => hc.1) y ⟨y.1, left_mono h hi x y, left_mono h ht y z⟩

def normT (A : Matrix) (lo : Nat → Int) : Matrix := fun j i => A i j - lo i
theorem norm_transpose (h : Monge A) (lo : Nat → Int) : Monge (normT A lo) := by
  intro x y a b hxy hab
  have := h a b x y hab hxy
  unfold normT
  omega

-- Eligibility may be checked against each opponent separately.
def Eligible (A : Matrix) (C : Nat → Prop) (i j : Nat) (d : Int) : Prop :=
  ∀ k, C k → A i j ≤ A i k + d
theorem threshold {lo d : Int} (ach : C k) (v : A i k = lo)
    (lb : ∀ c, C c → lo ≤ A i c) :
    Eligible A C i j d ↔ A i j - lo ≤ d := by
  constructor
  · intro e
    have := e k ach
    omega
  · intro e c hc
    have := lb c hc
    omega

theorem interval (h : Monge A) {t : Nat} {d : Int} (hir : i ≤ r) (hrt : r ≤ t)
    (x : Eligible A C i j d) (y : Eligible A C t j d) : Eligible A C r j d := by
  intro c hc
  rcases Nat.le_total c j with a|a
  · have := h i r c j hir a
    have := x c hc
    omega
  · have := h r t j c hrt a
    have := y c hc
    omega

-- A is now the untransposed residual matrix. lo(j)=lo(k)=b.
-- For left edges, use a witness p in column j and the left edge i of k.
theorem left_edge (h : Monge A) {p : Nat} {d b : Int} (col : j ≤ k)
    (attain : A p j = b) (lb : b ≤ A p k) (bd : b ≤ d)
    (atK : A i k ≤ d) (first : ∀ x, A x j ≤ d → r ≤ x) : r ≤ i := by
  have rp := first p (by omega)
  by_cases z : r ≤ i
  · exact z
  · have := h i p j k (by omega) col
    exact first i (by omega)

theorem right_edge (h : Monge A) {p : Nat} {d b : Int} (col : j ≤ k)
    (attain : A p k = b) (lb : b ≤ A p j) (bd : b ≤ d)
    (atJ : A i j ≤ d) (last : ∀ x, A x k ≤ d → x ≤ r) : i ≤ r := by
  have pr := last p (by omega)
  by_cases z : i ≤ r
  · exact z
  · have := h p i j k (by omega) col
    exact last i (by omega)

theorem deque_pop {l newR oldR x : Nat} {p q : Int}
    (started : l ≤ x) (alive : x ≤ oldR) (ends : oldR ≤ newR) (prio : p ≤ q) :
    l ≤ x ∧ x ≤ newR ∧ p ≤ q := ⟨started, Nat.le_trans alive ends, prio⟩

-- Count reduction + interpolation comparisons, and separately scans of
-- active rows, incoming columns, and outgoing stack. Base = no active row.
inductive Trace : Nat → Nat → Nat → Nat → Prop where
  | nil (m : Nat) : Trace 0 m 0 0
  | visit {n m s cmp scan popped stopped moves : Nat}
    (cap : s ≤ n) (pop : popped ≤ m) (stop : stopped ≤ m) (advance : moves ≤ s)
    (child : Trace (n/2) s cmp scan) :
    Trace n m (popped+stopped+moves+cmp) (n+m+s+scan)
theorem linear {n m c w : Nat} (a : Trace n m c w) :
    c ≤ 2*m+6*n ∧ w ≤ m+6*n := by
  induction a with
  | nil => omega
  | visit cap pop stop advance child ih => omega

-- Filtering s=t-H-32. G and W denote cardinalities, not vector sizes.
theorem in_request {low high t H G W v : Int}
    (lo : low ≤ t) (hi : t ≤ high) (pos : 1 ≤ v) (window : v ≤ W)
    (ok : 0 ≤ t-H-32-v) (cap : t-H-32-v ≤ G) :
    max 1 (low-(H+32)-(G+1)+1) ≤ v ∧ v ≤ min W (high-(H+32)) := by
  omega

theorem recovered_range {s v g q : Int}
    (vpos : 1 ≤ v) (qpos : 0 ≤ q)
    (feasible : 0 ≤ s ∧ s ≤ g+v) (merged : 0 ≤ s-q ∧ s-q ≤ g) :
    let back := if q ≥ v then 0 else v-q
    0 ≤ back ∧ back ≤ v ∧ 0 ≤ s-v+back ∧ s-v+back ≤ g := by
  dsimp
  split <;> omega

#print axioms tm_of_monge
#print axioms left_mono
#print axioms pop_safe
#print axioms pop_zero
#print axioms full_safe
#print axioms restrict_left
#print axioms interpolate
#print axioms norm_transpose
#print axioms threshold
#print axioms interval
#print axioms left_edge
#print axioms right_edge
#print axioms deque_pop
#print axioms linear
#print axioms in_request
#print axioms recovered_range
end Audit
