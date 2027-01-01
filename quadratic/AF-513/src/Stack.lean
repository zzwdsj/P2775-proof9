import Kernel

namespace Audit.Stack
open Audit
-- Top at the head. A is the active submatrix, indexed by row rank.
def link (A : Matrix) (x : Nat) : List Nat → Prop
  | [] => True
  | u :: us => u < x ∧ A us.length u ≤ A us.length x

def valid (A : Matrix) (C : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => C x ∧ link A x xs ∧ valid A C xs

-- This helper is called only with n > 0 in a nonempty visit.
def push (A : Matrix) (n x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if A ys.length x < A ys.length y then push A n x ys
    else if (y :: ys).length < n then x :: y :: ys else y :: ys

def sweep (A : Matrix) (n : Nat) (s : List Nat) : List Nat → List Nat
  | [] => s
  | x :: xs => sweep A n (push A n x s) xs

def asc : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ asc xs

variable {A : Matrix} {C : Nat → Prop} {n i w x : Nat}

theorem push_spec (tm : TM A) (hi : i < n) (best : Left A C i w)
    (cx : C x) (s : List Nat) (v : valid A C s) (cap : s.length ≤ n)
    (smaller : ∀ y ∈ s, y < x) :
    valid A C (push A n x s) ∧ (push A n x s).length ≤ n ∧
    (∀ z ∈ push A n x s, z ∈ s ∨ z = x) ∧
    (w ∈ s ∨ w = x → w ∈ push A n x s) := by
  induction s with
  | nil =>
    simp only [push, valid, link, List.length_cons, List.length_nil]
    exact ⟨⟨cx, trivial, trivial⟩, by omega, by simp, by simp⟩
  | cons y ys ih =>
    have cy := v.1
    have yx := smaller y (by simp)
    have len : ys.length + 1 ≤ n := cap
    rw [push]
    split
    next win =>
      have ne : w ≠ y := by
        intro eq
        subst w
        cases ys with
        | nil => exact pop_zero tm cx yx win best
        | cons u us =>
          have hu : u < y ∧ A us.length u ≤ A us.length y := v.2.1
          exact pop_safe (p := (u::us).length) tm v.2.2.1 cx hu.1 yx hu.2 win best
      obtain ⟨va, le, sub, keep⟩ := ih v.2.2 (by omega)
        (fun z hz => smaller z (List.mem_cons_of_mem _ hz))
      refine ⟨va, le, ?_, ?_⟩
      · intro z hz
        rcases sub z hz with a|a
        · exact Or.inl (List.mem_cons_of_mem y a)
        · exact Or.inr a
      · intro before
        apply keep
        simpa [ne] using before
    next lose =>
      have tie : A ys.length y ≤ A ys.length x := by omega
      split
      next room =>
        refine ⟨⟨cx, ⟨yx,tie⟩, v⟩, ?_, ?_, ?_⟩
        · simp only [List.length_cons] at room ⊢
          omega
        · intro z hz
          exact (List.mem_cons.mp hz).symm
        · intro hw
          exact List.mem_cons.mpr hw.symm
      next full =>
        have ne : w ≠ x := by
          intro eq
          subst w
          have h : i ≤ ys.length := by
            simp only [List.length_cons] at full
            omega
          exact full_safe tm h cy yx tie best
        exact ⟨v,cap,fun _ h => Or.inl h,fun h => h.resolve_right ne⟩

theorem sweep_spec (tm : TM A) (hi : i < n) (best : Left A C i w)
    (todo s : List Nat) (v : valid A C s) (cap : s.length ≤ n)
    (cols : ∀ x ∈ todo, C x) (sorted : asc todo)
    (before : ∀ y ∈ s, ∀ x ∈ todo, y < x) (has : w ∈ s ∨ w ∈ todo) :
    valid A C (sweep A n s todo) ∧ (sweep A n s todo).length ≤ n ∧
    w ∈ sweep A n s todo := by
  induction todo generalizing s with
  | nil => exact ⟨v,cap,by simpa using has⟩
  | cons x xs ih =>
    obtain ⟨va, le, sub, keep⟩ := push_spec tm hi best (cols x (by simp)) s v cap
      (fun y hy => before y hy x (by simp))
    rw [sweep]
    refine ih _ va le (fun z hz => cols z (List.mem_cons_of_mem _ hz)) sorted.2 ?_ ?_
    · intro y hy z hz
      rcases sub y hy with old|new
      · exact before y old z (List.mem_cons_of_mem _ hz)
      · exact new ▸ sorted.1 z hz
    · rcases has with old|more
      · exact Or.inl (keep (Or.inl old))
      · rcases List.mem_cons.mp more with head|tail
        · exact Or.inl (keep (Or.inr head))
        · exact Or.inr tail

theorem reduce (tm : TM A) (hi : i < n) (cols : List Nat) (sorted : asc cols)
    (best : Left A (fun x => x ∈ cols) i w) :
    (sweep A n [] cols).length ≤ n ∧ w ∈ sweep A n [] cols :=
  (sweep_spec tm hi best cols [] trivial (by simp) (fun _ h => h) sorted
    (by simp) (Or.inr best.1)).2

#print axioms push_spec
#print axioms sweep_spec
#print axioms reduce
end Audit.Stack
