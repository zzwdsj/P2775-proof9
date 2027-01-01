import Cursor
namespace Round2
open Audit Audit.Stack

-- n is the number of rows still to emit; off counts completed row pairs.
def odd (A : Matrix) : Matrix := fun i => A (2*i+1)
structure Answers (A : Matrix) (C : Nat → Prop) (off n : Nat) (out : Cols) : Prop where
  size : out.length = n
  row : ∀ i w, out[i]? = some w → Left A C (off+i) w

structure Filled where
  out : Cols
  moves : Nat
  rest : Cols
  deriving Repr

-- AF.cpp 37-46. The odd answer is already known. Carry the unread suffix,
-- not the original column list. The fourth case is unreachable by size.
def fill (A : Matrix) : Nat → Nat → Cols → Cols → Filled
  | 0, _, s, _ => ⟨[],0,s⟩
  | 1, off, s, _ =>
    let h := scan A (2*off) none s
    ⟨[h.win],h.moves,h.rest⟩
  | n+2, off, s, z::zs =>
    let h := scan A (2*off) (some z) s
    let t := fill A n (off+1) h.rest zs
    ⟨h.win::z::t.out,h.moves+t.moves,t.rest⟩
  | _+2, _, s, [] => ⟨[],0,s⟩

theorem answers_cons {A : Matrix} {C : Nat → Prop} {i n x : Nat} {xs : Cols}
    (h : Left A C i x) (t : Answers A C (i+1) n xs) : Answers A C i (n+1) (x::xs) := by
  refine ⟨by simp [t.size],?_⟩
  intro j w hj
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
    simpa [← hj] using h
  | succ j =>
    rw [show i+j.succ = i+1+j by omega]
    exact t.row j w (by simpa using hj)

theorem answers_tail {A : Matrix} {C : Nat → Prop} {i n x : Nat} {xs : Cols}
    (a : Answers A C i (n+1) (x::xs)) : Answers A C (i+1) n xs := by
  have len := a.size
  refine ⟨by simpa using len,?_⟩
  intro j w hj
  rw [show i+1+j=i+j.succ by omega]
  exact a.row j.succ w (by simpa using hj)

theorem answer_at {A : Matrix} {C : Nat → Prop} {off n : Nat} {xs : Cols}
    (a : Answers A C off n xs) {i : Nat} (lt : i < n) :
    ∃ w, xs[i]? = some w ∧ Left A C (off+i) w := by
  have h : i < xs.length := by rw [a.size]; exact lt
  have eq := List.getElem?_eq_getElem h
  exact ⟨_,eq,a.row _ _ eq⟩

theorem fill_ok {A : Matrix} (tm : TM A) (cols : Cols) (non : cols ≠ [])
    (order : asc cols) (n off : Nat) (s odds : Cols)
    (child : Answers (odd A) (InCols cols) off (n/2) odds)
    (sorted : asc s) (sub : Sub s cols)
    (ready : ∀ i w, 2*off ≤ i → i < 2*off+n → Left A (InCols cols) i w → w ∈ s) :
    Answers A (InCols cols) (2*off) n (fill A n off s odds).out ∧
    (fill A n off s odds).moves + (fill A n off s odds).rest.length = s.length := by
  induction odds generalizing n off s with
  | nil =>
    have len := child.size
    simp only [List.length_nil] at len
    have casesN : n = 0 ∨ n = 1 := by omega
    rcases casesN with rfl|rfl
    · exact ⟨⟨rfl,by simp [fill]⟩,by simp [fill]⟩
    · obtain ⟨w,m⟩ := left_exists A (2*off) cols non order
      have h := scan_ok m none s sorted sub (ready _ _ (by omega) (by omega) m) (by simp)
      simp only [fill]
      refine ⟨answers_cons ?_ ⟨rfl, by simp⟩,h.account⟩
      rw [h.correct]
      exact m
  | cons z zs ih =>
    have len := child.size
    simp only [List.length_cons] at len
    obtain ⟨q,rfl⟩ : ∃ q, n = q+2 := ⟨n-2,by omega⟩
    have zo : Left A (InCols cols) (2*off+1) z := child.row 0 z (by simp)
    obtain ⟨w,m⟩ := left_exists A (2*off) cols non order
    have mem := ready _ _ (by omega) (by omega) zo
    let h := scan A (2*off) (some z) s
    have hs : ScanSpec s (some z) w h := by
      apply scan_ok m _ s sorted sub (ready _ _ (by omega) (by omega) m)
      intro e he
      have eq := Option.some.inj he
      subst e
      exact ⟨mem,left_mono tm (by omega) m zo⟩
    rw [show (q+2)/2=q/2+1 by omega] at child
    have nxt : ∀ i x, 2*(off+1) ≤ i → i < 2*(off+1)+q →
        Left A (InCols cols) i x → x ∈ h.rest := by
      intro i x lo hi hx
      exact (hs.endpoint z rfl).2 x (ready i x (by omega) (by omega) hx)
        (left_mono tm (by omega) zo hx)
    obtain ⟨t,cost⟩ := ih q (off+1) h.rest (answers_tail child) hs.sorted
      (fun x hx => sub x (hs.subset x hx)) nxt
    rw [show 2*(off+1)=2*off+1+1 by omega] at t
    rw [fill]
    refine ⟨answers_cons (x := h.win) ?_ (answers_cons zo t),?_⟩
    · rw [hs.correct]
      exact m
    · change h.moves + (fill A q (off+1) h.rest zs).moves +
        (fill A q (off+1) h.rest zs).rest.length = s.length
      have := hs.account
      omega

#print axioms answers_cons
#print axioms answers_tail
#print axioms answer_at
#print axioms fill_ok
end Round2
