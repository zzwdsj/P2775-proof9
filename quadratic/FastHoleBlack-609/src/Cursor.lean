import Stack
namespace Round2
open Audit Audit.Stack
abbrev Cols := List Nat
def InCols (s : Cols) : Nat → Prop := fun x => x ∈ s
def Sub (s t : Cols) : Prop := ∀ x ∈ s, x ∈ t

theorem left_exists (A : Matrix) (i : Nat) (s : Cols) (non : s ≠ []) (order : asc s) :
    ∃ w, Left A (InCols s) i w := by
  induction s with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x,by simp [Left,InCols]⟩
    obtain ⟨y,hy⟩ := ih h order.2
    by_cases c : A i x ≤ A i y
    · refine ⟨x,by simp [InCols],?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|mem
      · omega
      · have := order.1 k mem
        have := (hy.2 k mem).1
        omega
    · refine ⟨y,List.mem_cons_of_mem _ hy.1,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|mem
      · omega
      · exact hy.2 k mem

theorem left_unique {A : Matrix} {C : Nat → Prop} {i u v : Nat}
    (x : Left A C i u) (y : Left A C i v) : u = v := by
  have hx := x.2 v y.1
  have hy := y.2 u x.1
  omega

structure Result where
  win : Nat
  rest : Cols
  moves : Nat
  deriving Repr

-- AF.cpp 39-44. With no following odd row, stop at the final column.
-- cur :: tail is st[p..], b is w. A transition consumes exactly one link.
def walk (A : Matrix) (i : Nat) (stop : Option Nat) (cur b : Nat) : Cols → Result
  | [] => ⟨b,[cur],0⟩
  | y :: ys =>
    if stop = some cur then ⟨b,cur :: y :: ys,0⟩
    else
      let out := walk A i stop y (if A i y < A i b then y else b) ys
      ⟨out.win,out.rest,out.moves+1⟩

def scan (A : Matrix) (i : Nat) (stop : Option Nat) : Cols → Result
  | [] => ⟨0,[],0⟩
  | x :: xs => walk A i stop x x xs

structure ScanSpec (input : Cols) (stop : Option Nat) (w : Nat) (o : Result) : Prop where
  correct : o.win = w
  sorted : asc o.rest
  subset : Sub o.rest input
  account : o.moves + o.rest.length = input.length
  endpoint : ∀ e, stop = some e → o.rest.head? = some e ∧
    ∀ z ∈ input, e ≤ z → z ∈ o.rest
  terminal : stop = none → o.rest.length = 1

theorem walk_ok {A : Matrix} {C : Nat → Prop} {i w : Nat} (best : Left A C i w)
    (stop : Option Nat) (cur b : Nat) (xs : Cols) (order : asc (cur::xs))
    (all : ∀ x ∈ cur::xs, C x) (cb : C b) (bc : b ≤ cur)
    (live : w = b ∨ w ∈ xs)
    (bound : ∀ e, stop = some e → e ∈ cur::xs ∧ w ≤ e) :
    ScanSpec (cur::xs) stop w (walk A i stop cur b xs) := by
  induction xs generalizing cur b with
  | nil =>
    have eq : w = b := by simpa using live
    refine ⟨eq.symm,order,fun _ h => h,rfl,?_,fun _ => rfl⟩
    intro e h
    have he : e = cur := by simpa using (bound e h).1
    exact ⟨by simp [walk,he],fun _ m _ => m⟩
  | cons y ys ih =>
    rw [walk]
    split
    next hit =>
      have wc := (bound cur hit).2
      have eq : w = b := by
        rcases live with e|m
        · exact e
        · have := order.1 w m
          omega
      refine ⟨eq.symm,order,fun _ h => h,by simp,?_,by simp [hit]⟩
      intro e h
      rw [hit] at h
      exact ⟨by simp [Option.some.inj h], fun _ m _ => m⟩
    next miss =>
      let z := if A i y < A i b then y else b
      have cy := all y (by simp)
      have xy := order.1 y (by simp)
      have cz : C z := by unfold z; split <;> assumption
      have zy : z ≤ y := by unfold z; split <;> omega
      have next : w = z ∨ w ∈ ys := by
        rcases live with eq|mem
        · have := (best.2 y cy).1
          subst w
          left
          unfold z
          split <;> omega
        · rcases List.mem_cons.mp mem with eq|later
          · have := (best.2 b cb).2 (by omega)
            subst w
            exact Or.inl (by simp [z,this])
          · exact Or.inr later
      have hi : ∀ e, stop = some e → e ∈ y::ys ∧ w ≤ e := by
        intro e h
        obtain ⟨m,t⟩ := bound e h
        exact ⟨(List.mem_cons.mp m).resolve_left (by intro eq; subst e; contradiction), t⟩
      have q := ih y z order.2 (fun a m => all a (List.mem_cons_of_mem _ m)) cz zy next hi
      refine ⟨q.correct,q.sorted,fun x h => List.mem_cons_of_mem _ (q.subset x h),?_,?_,q.terminal⟩
      · change (walk A i stop y z ys).moves+1+(walk A i stop y z ys).rest.length =
          (cur::y::ys).length
        have := q.account
        simp only [List.length_cons] at *
        omega
      · intro e h
        have big := order.1 e (hi e h).1
        refine ⟨(q.endpoint e h).1,?_⟩
        intro a m le
        exact (q.endpoint e h).2 a ((List.mem_cons.mp m).resolve_left (by omega)) le

theorem scan_ok {A : Matrix} {C : Nat → Prop} {i w : Nat} (best : Left A C i w)
    (stop : Option Nat) (s : Cols) (order : asc s) (all : ∀ x ∈ s, C x)
    (live : w ∈ s) (bound : ∀ e, stop = some e → e ∈ s ∧ w ≤ e) :
    ScanSpec s stop w (scan A i stop s) := by
  cases s with
  | nil => contradiction
  | cons x xs =>
    exact walk_ok best stop x x xs order all (all x (by simp)) (Nat.le_refl x) (List.mem_cons.mp live) bound

#print axioms left_exists
#print axioms left_unique
#print axioms walk_ok
#print axioms scan_ok
end Round2
