import Paint
namespace Round2
open Audit

-- AF.cpp 87-107. Across h only strict priority improvement replaces win.
def pick (p : Priority) : Option Nat → Option Nat → Option Nat
  | a, none => a
  | none, b => b
  | some x, some y => if p y > p x then some y else some x

def eligible (t : Tables) (m : Nat) (d : Int) (i k j : Nat) : Prop :=
  j < m ∧ t.D i j ≤ d ∧ 0 ≤ t.h j ∧ t.h j < (k:Int)

def wins (p : Priority) (t : Tables) (j u : Nat) : Prop :=
  p u ≤ p j ∧ (p u = p j → t.h j ≤ t.h u ∧ (t.h j = t.h u → u ≤ j))

def Best (p : Priority) (t : Tables) (ok : Nat → Prop) : Option Nat → Prop
  | none => ∀ j, ¬ok j
  | some j => ok j ∧ ∀ u, ok u → wins p t j u

variable {t : Tables} {p : Priority} {m i k : Nat} {d : Int}

theorem enlarge {x y : Option Nat} (a : Best p t (eligible t m d i k) x)
    (b : Choice p (InGroup t m d k i) y) :
    Best p t (eligible t m d i (k+1)) (pick p x y) := by
  have partition : ∀ j, eligible t m d i (k+1) j ↔
      eligible t m d i k j ∨ InGroup t m d k i j := by
    intro j
    unfold eligible InGroup
    omega
  cases x with
  | none =>
    cases y with
    | none =>
      intro j h
      exact ((partition j).mp h).elim (a j) (b j)
    | some y =>
      refine ⟨(partition y).mpr (Or.inr b.1),?_⟩
      intro u hu
      have e := ((partition u).mp hu).resolve_left (a u)
      have z := b.2 u e
      have eq := b.1.2.1
      unfold wins
      unfold beats at z
      have := e.2.1
      omega
  | some x =>
    cases y with
    | none =>
      exact ⟨(partition x).mpr (Or.inl a.1),fun u h =>
        a.2 u (((partition u).mp h).resolve_right (b u))⟩
    | some y =>
      have ex := a.1.2.2.2
      have ey := b.1.2.1
      rw [pick]
      split
      next higher =>
        refine ⟨(partition y).mpr (Or.inr b.1),?_⟩
        intro u hu
        rcases (partition u).mp hu with old|new
        · have := (a.2 u old).1
          unfold wins
          omega
        · have z := b.2 u new
          have := new.2.1
          unfold beats at z
          unfold wins
          omega
      next lower =>
        refine ⟨(partition x).mpr (Or.inl a.1),?_⟩
        intro u hu
        rcases (partition u).mp hu with old|new
        · exact a.2 u old
        · have := (b.2 u new).1
          have := new.2.1
          unfold wins
          omega

-- The finite h filters preserve increasing j. Count their actual total size.
def used (t : Tables) (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => used t m k + (bucket t m k).length

theorem filtered_sum (t : Tables) (k : Nat) (xs : Cols) :
    (xs.filter (fun j => decide (0 ≤ t.h j ∧ t.h j < (k:Int)))).length +
    (xs.filter (fun j => decide (t.h j = (k:Int)))).length =
    (xs.filter (fun j => decide (0 ≤ t.h j ∧ t.h j < (↑(k+1):Int)))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases lt : 0 ≤ t.h x ∧ t.h x < (k:Int)
    · have ne : t.h x ≠ (k:Int) := by omega
      have h : 0 ≤ t.h x ∧ t.h x < (↑(k+1):Int) := by omega
      simp only [List.filter_cons,decide_eq_true lt,decide_eq_true h,decide_eq_false ne,
        Bool.false_eq_true,if_true,if_false,List.length_cons]
      omega
    · by_cases eq : t.h x = (k:Int)
      · have h : 0 ≤ t.h x ∧ t.h x < (↑(k+1):Int) := by omega
        simp only [List.filter_cons,decide_eq_false lt,decide_eq_true h,decide_eq_true eq,
          Bool.false_eq_true,if_true,if_false,List.length_cons]
        omega
      · have h : ¬(0 ≤ t.h x ∧ t.h x < (↑(k+1):Int)) := by omega
        simp only [List.filter_cons,decide_eq_false lt,decide_eq_false h,decide_eq_false eq,
          Bool.false_eq_true,if_true,if_false]
        exact ih

theorem used_le (t : Tables) (m k : Nat) : used t m k ≤ m := by
  have eq : used t m k =
      ((List.range m).filter (fun j => decide (0 ≤ t.h j ∧ t.h j < (k:Int)))).length := by
    induction k with
    | zero =>
      have h : ∀ x : Int, ¬(0 ≤ x ∧ x < (↑(0:Nat):Int)) := by intro x; omega
      rw [used]
      have q : ((List.range m).filter (fun j => decide (0 ≤ t.h j ∧ t.h j < (↑(0:Nat):Int)))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j _
        simp [h]
      rw [q]; rfl
    | succ k ih =>
      rw [used,ih]
      exact filtered_sum t k (List.range m)
  rw [eq]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

structure Layer where
  atRow : Nat → Option Nat
  left : Nat
  right : Nat

def layers (p : Priority) (t : Tables) (n m : Nat) (d : Int) : Nat → Layer
  | 0 => ⟨fun _ => none,0,0⟩
  | k+1 =>
    let prev := layers p t n m d k
    let o := stream t n m d k
    let a := (groupRows p o n).toArray
    ⟨fun i => pick p (prev.atRow i) (a[i]?.getD none),prev.left+o.left,prev.right+o.right⟩

theorem layers_ok {A : Matrix} {n : Nat} (s : TableSpec A n m t)
    (p : Priority) (d : Int) (k : Nat) (cap : (k:Int) ≤ d+1) :
    let a := layers p t n m d k
    a.left ≤ k*n+used t m k ∧ a.right ≤ k*n+used t m k ∧
    ∀ i, i < n → Best p t (eligible t m d i k) (a.atRow i) := by
  induction k with
  | zero =>
    refine ⟨by simp [layers],by simp [layers],?_⟩
    intro i _ j he
    unfold eligible at he
    omega
  | succ k ih =>
    obtain ⟨x,y,z⟩ := ih (by omega)
    obtain ⟨l,r,_,rows⟩ := group_ok s (by omega : (k:Int) ≤ d) p
    simp only [layers,used,Nat.succ_mul]
    refine ⟨by omega,by omega,?_⟩
    intro i hi
    obtain ⟨ans,eq,h⟩ := rows i hi
    simpa [eq] using (show Best p t (eligible t m d i (k+1))
      (pick p ((layers p t n m d k).atRow i) ((groupRows p (stream t n m d k) n)[i]?.getD none)) from
      by rw [eq]; exact enlarge (z i hi) h)

def budget (p : Priority) (t : Tables) (n m d : Nat) := layers p t n m d (d+1)

theorem budget_ok {A : Matrix} {n : Nat} (s : TableSpec A n m t)
    (p : Priority) (d : Nat) :
    let a := budget p t n m d
    a.left ≤ (d+1)*n+m ∧ a.right ≤ (d+1)*n+m ∧
    ∀ i, i < n → ∃ j, a.atRow i = some j ∧
      j < m ∧ A i j ≤ t.lo i + d ∧ ∀ k, k < m → A i k ≤ t.lo i + d → wins p t j k := by
  obtain ⟨l,r,b⟩ := layers_ok s p d (d+1) (by omega)
  have bound := used_le t m (d+1)
  unfold budget
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  have iff : ∀ j, eligible t m d i (d+1) j ↔ j < m ∧ A i j ≤ t.lo i + d := by
    intro j
    unfold eligible
    rw [s.diff]
    by_cases hj : j < m
    · obtain ⟨⟨x,xn,hx⟩,low⟩ := s.col j hj
      have := (s.row x xn).2 j hj
      have := low i hi
      have := s.diff i j
      omega
    · omega
  have h := b i hi
  cases eq : (layers p t n m d (d+1)).atRow i with
  | none =>
    rw [eq] at h
    obtain ⟨j,hj,zero⟩ := (s.row i hi).1
    rw [s.diff] at zero
    exact False.elim (h j ((iff j).mpr ⟨hj,by omega⟩))
  | some j =>
    rw [eq] at h
    obtain ⟨a,c⟩ := (iff j).mp h.1
    exact ⟨j,rfl,a,c,fun k km b => h.2 k ((iff k).mpr ⟨km,b⟩)⟩

#print axioms enlarge
#print axioms filtered_sum
#print axioms used_le
#print axioms layers_ok
#print axioms budget_ok
end Round2
