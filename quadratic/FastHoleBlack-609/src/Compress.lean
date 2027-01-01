import Cursor
namespace Round2
open Audit Audit.Stack

structure Red where
  st : Cols
  height : Nat
  pops : Nat
  stops : Nat
  deriving Repr

-- AF.cpp 27-35. The cached height is the C++ vector size. No list length
-- is recomputed by this implementation of the inner loop.
def insertCol (A : Matrix) (n x : Nat) : Nat → Cols → Red
  | _, [] => ⟨[x],1,0,0⟩
  | h, y::ys =>
    if A (h-1) x < A (h-1) y then
      let t := insertCol A n x (h-1) ys
      ⟨t.st,t.height,t.pops+1,t.stops⟩
    else if h < n then ⟨x::y::ys,h+1,0,1⟩ else ⟨y::ys,h,0,1⟩

def compress (A : Matrix) (n : Nat) : Nat → Cols → Cols → Red
  | h, s, [] => ⟨s,h,0,0⟩
  | h, s, x::xs =>
    let p := insertCol A n x h s
    let t := compress A n p.height p.st xs
    ⟨t.st,t.height,p.pops+t.pops,p.stops+t.stops⟩

structure RedSpec (expect : Cols) (initial inputs : Nat) (r : Red) : Prop where
  eq : r.st = expect
  height : r.height = r.st.length
  amort : r.pops + r.height ≤ initial + inputs
  breaks : r.stops ≤ inputs

theorem insert_ok (A : Matrix) (n x h : Nat) (s : Cols) (size : h = s.length) :
    RedSpec (push A n x s) h 1 (insertCol A n x h s) := by
  induction s generalizing h with
  | nil =>
    subst h
    exact ⟨rfl,rfl,by simp [insertCol],by simp [insertCol]⟩
  | cons y ys ih =>
    subst h
    simp only [insertCol,push,List.length_cons,Nat.add_sub_cancel]
    split
    next win =>
      have a := ih ys.length rfl
      refine ⟨a.eq,a.height,?_,a.breaks⟩
      have := a.amort
      dsimp only
      omega
    next lose =>
      split <;> exact ⟨rfl,rfl,by simp,by simp⟩

theorem compress_ok (A : Matrix) (n h : Nat) (s cols : Cols) (size : h = s.length) :
    RedSpec (sweep A n s cols) h cols.length (compress A n h s cols) := by
  induction cols generalizing h s with
  | nil => exact ⟨rfl,size,by simp [compress],by simp [compress]⟩
  | cons x xs ih =>
    let p := insertCol A n x h s
    have a : RedSpec (push A n x s) h 1 p := insert_ok A n x h s size
    have b := ih p.height p.st a.height
    rw [compress,sweep,← a.eq]
    refine ⟨b.eq,b.height,?_,?_⟩
    · change p.pops + (compress A n p.height p.st xs).pops +
        (compress A n p.height p.st xs).height ≤ h + (x::xs).length
      have := a.amort
      have := b.amort
      rw [List.length_cons]
      omega
    · change p.stops + (compress A n p.height p.st xs).stops ≤ (x::xs).length
      have := a.breaks
      have := b.breaks
      rw [List.length_cons]
      omega

theorem asc_snoc {xs : Cols} {z : Nat} (a : asc xs) (b : ∀ x ∈ xs, x < z) :
    asc (xs ++ [z]) := by
  induction xs with
  | nil => simp [asc]
  | cons x xs ih =>
    rw [List.cons_append]
    refine ⟨?_,ih a.2 (fun y m => b y (List.mem_cons_of_mem _ m))⟩
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact a.1 _ h
    · have e : y = z := by simpa using h
      subst y
      exact b x (by simp)

theorem valid_top {A : Matrix} {C : Nat → Prop} {z : Nat} {xs : Cols}
    (v : valid A C (z::xs)) : ∀ x ∈ xs, x < z := by
  induction xs generalizing z with
  | nil => simp
  | cons y ys ih =>
    have yz : y < z := v.2.1.1
    intro x m
    rcases List.mem_cons.mp m with rfl|h
    · exact yz
    · exact Nat.lt_trans (ih v.2.2 _ h) yz

theorem valid_asc {A : Matrix} {C : Nat → Prop} (s : Cols) (v : valid A C s) :
    asc s.reverse ∧ ∀ x ∈ s.reverse, C x := by
  induction s with
  | nil => simp [asc]
  | cons y ys ih =>
    obtain ⟨a,b⟩ := ih v.2.2
    rw [List.reverse_cons]
    refine ⟨asc_snoc a (fun x h => valid_top v _ (List.mem_reverse.mp h)),?_⟩
    intro x h
    rcases List.mem_append.mp h with m|m
    · exact b x m
    · have e : x=y := by simpa using m
      subst x
      exact v.1

structure Reduced (A : Matrix) (n : Nat) (cols : Cols) (r : Red) : Prop where
  order : asc r.st.reverse
  sub : Sub r.st.reverse cols
  non : r.st.reverse ≠ []
  cap : r.st.reverse.length ≤ n
  height : r.height = r.st.reverse.length
  pops : r.pops ≤ cols.length
  stops : r.stops ≤ cols.length
  keep : ∀ i w, i < n → Left A (InCols cols) i w → w ∈ r.st.reverse

theorem reduced {A : Matrix} (tm : TM A) {n : Nat} (pos : 0 < n) {cols : Cols}
    (non : cols ≠ []) (sorted : asc cols) : Reduced A n cols (compress A n 0 [] cols) := by
  let r := compress A n 0 [] cols
  have a : RedSpec (sweep A n [] cols) 0 cols.length r := compress_ok A n 0 [] cols rfl
  obtain ⟨w,b⟩ := left_exists A 0 cols non sorted
  obtain ⟨v,c,m⟩ := sweep_spec tm pos b cols [] trivial (by simp)
    (fun _ h => h) sorted (by simp) (Or.inr b.1)
  rw [← a.eq] at v c m
  obtain ⟨o,sub⟩ := valid_asc _ v
  change Reduced A n cols r
  refine ⟨o,sub,?_,by simpa using c,by simpa using a.height,?_,a.breaks,?_⟩
  · exact List.ne_nil_of_mem (List.mem_reverse.mpr m)
  · have := a.amort
    omega
  · intro i x hi hx
    rw [a.eq]
    exact List.mem_reverse.mpr (Audit.Stack.reduce tm hi cols sorted hx).2

#print axioms insert_ok
#print axioms compress_ok
#print axioms asc_snoc
#print axioms valid_top
#print axioms valid_asc
#print axioms reduced
end Round2
