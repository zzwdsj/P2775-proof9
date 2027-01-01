import Selector
namespace Bridge.RAM
open Audit Audit.Stack Round2

-- none is an unwritten slot. Physical rows start at step-1.
abbrev Mem := Nat → Option Nat
def put (m : Mem) (atRow w : Nat) : Mem := fun i => if i=atRow then some w else m i
def Stored (m : Mem) (stride : Nat) : Nat → Cols → Prop
  | _, [] => True
  | i, w::ws => m i = some w ∧ Stored m stride (i+stride) ws

theorem earlier {m : Mem} {s i a w : Nat} {xs : Cols} (lt : a < i)
    (h : Stored m s i xs) : Stored (put m a w) s i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    rw [Stored] at h ⊢
    exact ⟨by simp [put,show i ≠ a by omega,h.1],ih (by omega) h.2⟩

theorem cursor (A : Matrix) (i : Nat) (stop : Option Nat) (x w : Nat) (xs : Cols)
    (ord : asc (x::xs)) :
    let r := walk A i stop x w xs
    r.rest ≠ [] ∧ asc r.rest ∧ r.rest.getLast? = (x::xs).getLast? := by
  induction xs generalizing x w with
  | nil => simp [walk,asc]
  | cons y ys ih =>
    rw [walk]
    split
    · exact ⟨by simp,ord,rfl⟩
    · exact ih y _ ord.2

theorem last_walk (A : Matrix) (i x w : Nat) (xs : Cols) (ord : asc (x::xs)) :
    walk A i (x::xs).getLast? x w xs = walk A i none x w xs := by
  induction xs generalizing x w with
  | nil => rfl
  | cons y ys ih =>
    have ne : (x::y::ys).getLast? ≠ some x := by
      intro eq
      have m : x ∈ y::ys := List.mem_of_getLast? eq
      have := ord.1 x m
      omega
    rw [walk,if_neg ne,walk,if_neg (by simp : ¬(none : Option Nat) = some x)]
    change _ = _
    have eq : (x::y::ys).getLast? = (y::ys).getLast? := rfl
    rw [eq,ih _ _ ord.2]

-- Error on an uninitialized ans[i+step] or an empty st[p..].
-- The terminal iteration uses st.back() instead of the abstract none endpoint.
def interp (A : Matrix) (step : Nat) : Nat → Nat → Nat → Cols → Mem → Option Mem
  | 0, _, _, _, m => some m
  | _+1, _, _, [], _ => none
  | 1, off, i, x::xs, m =>
    let h := scan A (2*off) (x::xs).getLast? (x::xs)
    some (put m i h.win)
  | n+2, off, i, x::xs, m =>
    match m (i+step) with
    | none => none
    | some e =>
      let h := scan A (2*off) (some e) (x::xs)
      interp A step n (off+1) (i+step+step) h.rest (put m i h.win)

theorem interp_ok (A : Matrix) {step : Nat} (pos : 0 < step)
    (n off i : Nat) (s odds : Cols) (m : Mem)
    (size : odds.length = n/2) (non : s ≠ []) (ord : asc s)
    (child : Stored m (2*step) (i+step) odds) :
    ∃ out, interp A step n off i s m = some out ∧
      Stored out step i (fill A n off s odds).out ∧ ∀ a, a < i → out a = m a := by
  induction odds generalizing n off i s m with
  | nil =>
    simp only [List.length_nil] at size
    have : n=0 ∨ n=1 := by omega
    rcases this with rfl|rfl
    · exact ⟨m,rfl,trivial,fun _ _ => rfl⟩
    · cases s with
      | nil => contradiction
      | cons x xs =>
        simp only [interp,scan,last_walk _ _ _ _ _ ord,fill,Stored]
        exact ⟨_,rfl,⟨by simp [put],trivial⟩,fun a lt => by simp [put,show a ≠ i by omega]⟩
  | cons z zs ih =>
    simp only [List.length_cons] at size
    obtain ⟨q,rfl⟩ : ∃ q, n=q+2 := ⟨n-2,by omega⟩
    cases s with
    | nil => contradiction
    | cons x xs =>
      rw [Stored] at child
      let h := scan A (2*off) (some z) (x::xs)
      have cur := cursor A (2*off) (some z) x x xs ord
      have next : Stored (put m i h.win) (2*step) (i+step+step+step) zs := by
        rw [show i+step+step+step=i+step+2*step by omega]
        exact earlier (by omega) child.2
      obtain ⟨t,run,slots,keep⟩ := ih q (off+1) (i+step+step) h.rest (put m i h.win)
        (by omega) cur.1 cur.2.1 next
      refine ⟨t,?_,?_,?_⟩
      · rw [interp,child.1]
        exact run
      · rw [fill]
        refine ⟨?_,?_,slots⟩
        · rw [keep i (by omega)]; simp [put,h]
        · rw [keep (i+step) (by omega)]
          simp [put,show i+step ≠ i by omega,child.1]
      · intro a lt
        rw [keep a (by omega)]
        simp [put,show a ≠ i by omega]

def drive (A : Matrix) (step n : Nat) (cols : Cols) (m : Mem) : Option Mem :=
  if n = 0 then some m else
    let a := active A step
    let st := (compress a n 0 [] cols).st.reverse
    (drive A (2*step) (n/2) st m).bind (interp a step n 0 (step-1) st)
termination_by n
decreasing_by omega

theorem drive_ok (A : Matrix) (step n : Nat) (cols : Cols) (m : Mem)
    (pos : 0 < step) (tm : TM (active A step)) (non : cols ≠ []) (ord : asc cols) :
    ∃ out, drive A step n cols m = some out ∧
      Stored out step (step-1) (visit A step n cols).out := by
  induction n using Nat.strongRecOn generalizing step cols with
  | ind n ih =>
    rw [drive,visit]
    by_cases z : n=0
    · rw [if_pos z,if_pos z]; exact ⟨_,rfl,trivial⟩
    rw [if_neg z,if_neg z]
    let a := active A step
    let st := (compress a n 0 [] cols).st.reverse
    have red := reduced tm (by omega : 0 < n) non ord
    have mt : TM (active A (2*step)) := by rw [double_step];exact odd_tm tm
    obtain ⟨mid,run,slots⟩ := ih (n/2) (by omega) (2*step) st (by omega) mt red.non red.order
    have len := (visit_ok A (2*step) (n/2) st mt red.non red.order).answers.size
    rw [show 2*step-1=step-1+step by omega] at slots
    obtain ⟨out,f,s,_⟩ := interp_ok a pos n 0 (step-1) st _ mid len red.non red.order slots
    refine ⟨out,?_,s⟩
    change (drive A (2*step) (n/2) st m).bind _ = some out
    rw [run]
    exact f

#print axioms earlier
#print axioms cursor
#print axioms last_walk
#print axioms interp_ok
#print axioms drive_ok
end Bridge.RAM
