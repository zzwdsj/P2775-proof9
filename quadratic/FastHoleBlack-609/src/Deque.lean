import Bands
namespace Round2
abbrev Priority := Nat → Int
def beats (p : Priority) (j k : Nat) : Prop :=
  p k ≤ p j ∧ (p k = p j → k ≤ j)
def Before (a b : Event) : Prop := a.j < b.j ∧ a.l ≤ b.l ∧ a.r ≤ b.r
def Decr (p : Priority) (a b : Event) : Prop := p a.j > p b.j
def Live (a : Event) (i : Nat) := a.l ≤ i ∧ i < a.r

-- Logical head-to-tail deque. Back comparisons on unwind stop on the
-- first strict winner. This list model counts comparisons, not list copies.
def trimBack (p : Priority) (e : Event) : List Event → List Event
  | [] => []
  | x::xs =>
    match trimBack p e xs with
    | [] => if p x.j ≤ p e.j then [] else [x]
    | y::ys => x::y::ys

def enqueue (p : Priority) (e : Event) (q : List Event) := trimBack p e q ++ [e]

def expire (i : Nat) : List Event → List Event
  | [] => []
  | x::xs => if x.r ≤ i then expire i xs else x::xs

variable {p : Priority} {q : List Event} {e : Event} {i : Nat}

theorem trim_ok (o : q.Pairwise (Decr p)) (e : Event) :
    (trimBack p e q).Pairwise (Decr p) ∧
    (∀ x ∈ trimBack p e q, x ∈ q ∧ p e.j < p x.j) ∧
    (∀ x ∈ q, p e.j < p x.j → x ∈ trimBack p e q) := by
  induction q with
  | nil => simp [trimBack]
  | cons a q ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp o
    obtain ⟨order,sub,keep⟩ := ih tail
    rw [trimBack]
    cases h : trimBack p e q with
    | nil =>
      rw [h] at keep
      dsimp only
      split
      next le =>
        refine ⟨by simp,by simp,?_⟩
        intro x m lt
        rcases List.mem_cons.mp m with rfl|b
        · omega
        · exact keep x b lt
      next gt =>
        refine ⟨by simp,?_,?_⟩
        · intro x m
          have : x = a := by simpa using m
          subst x
          exact ⟨by simp, by omega⟩
        · intro x m lt
          rcases List.mem_cons.mp m with rfl|b
          · simp
          · have := keep x b lt
            contradiction
    | cons y ys =>
      rw [h] at order sub keep
      have b := sub y (by simp)
      have ab : p a.j > p y.j := first y b.1
      refine ⟨List.pairwise_cons.mpr ⟨fun x m => first x (sub x m).1,order⟩,?_,?_⟩
      · intro x m
        rcases List.mem_cons.mp m with rfl|mem
        · exact ⟨by simp,by omega⟩
        · exact ⟨List.mem_cons_of_mem _ (sub x mem).1,(sub x mem).2⟩
      · intro x m lt
        rcases List.mem_cons.mp m with rfl|mem
        · simp
        · exact List.mem_cons_of_mem _ (keep _ mem lt)

theorem expire_ok (o : q.Pairwise (Decr p)) (i : Nat) :
    (expire i q).Pairwise (Decr p) ∧ (∀ x ∈ expire i q, x ∈ q) ∧
    (∀ x ∈ q, i < x.r → x ∈ expire i q) ∧
    (∀ x xs, expire i q = x::xs → i < x.r) := by
  induction q with
  | nil => simp [expire]
  | cons x xs ih =>
    rw [expire]
    split
    next h =>
      obtain ⟨a,b,c,d⟩ := ih (List.pairwise_cons.mp o).2
      refine ⟨a,fun y m => List.mem_cons_of_mem _ (b y m),?_,d⟩
      intro y m hy
      exact c _ ((List.mem_cons.mp m).resolve_left (by intro eq; subst y; omega)) hy
    next h =>
      refine ⟨o,fun _ m => m,fun _ m _ => m,?_⟩
      intro y ys eq
      have e := (List.cons.inj eq).1
      subst y
      omega

structure Inv (p : Priority) (all todo q : List Event) (i : Nat) : Prop where
  order : q.Pairwise (Decr p)
  future : todo.Pairwise Before
  pending : ∀ x ∈ todo, x ∈ all
  old : ∀ x ∈ q, x ∈ all ∧ x.l ≤ i ∧ ∀ y ∈ todo, Before x y
  cover : ∀ k, i ≤ k → ∀ x ∈ all, Live x k →
    x ∈ todo ∨ ∃ y ∈ q, k < y.r ∧ beats p y.j x.j

variable {all todo : List Event}

theorem enqueue_ok (v : Inv p all (e::todo) q i) (le : e.l ≤ i) :
    Inv p all todo (enqueue p e q) i := by
  obtain ⟨ord,sub,keep⟩ := trim_ok v.order e
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp v.future
  have add : e ∈ enqueue p e q := by simp [enqueue]
  refine ⟨?_,rest,fun x m => v.pending _ (List.mem_cons_of_mem _ m),?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨ord,by simp,?_⟩
    intro x m y hy
    have : y=e := by simpa using hy
    subst y
    exact (sub _ m).2
  · intro x m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨a,b,c⟩ := v.old _ (sub x h).1
      exact ⟨a,b,fun y hy => c y (List.mem_cons_of_mem _ hy)⟩
    · have : x=e := by simpa using h
      subst x
      exact ⟨v.pending _ (by simp),le,first⟩
  · intro k ik x mem live
    rcases v.cover k ik x mem live with pend|⟨y,ym,yr,yb⟩
    · rcases List.mem_cons.mp pend with eq|h
      · subst x
        exact Or.inr ⟨e,add,live.2,by unfold beats; omega⟩
      · exact Or.inl h
    · right
      by_cases hi : p e.j < p y.j
      · exact ⟨y,List.mem_append.mpr (Or.inl (keep y ym hi)),yr,yb⟩
      · have u := (v.old y ym).2.2 e (by simp)
        unfold Before at u
        unfold beats at yb
        exact ⟨e,add,by omega,by unfold beats; omega⟩

-- Characterize an optional output fully, including the no-active-column case.
def Choice (p : Priority) (ok : Nat → Prop) : Option Nat → Prop
  | none => ∀ j, ¬ok j
  | some j => ok j ∧ ∀ k, ok k → beats p j k

def Active (all : List Event) (i j : Nat) : Prop :=
  ∃ e ∈ all, e.j = j ∧ Live e i

theorem front_ok (v : Inv p all todo q i) (later : ∀ x ∈ todo, i < x.l) :
    Choice p (Active all i) ((expire i q).head?.map Event.j) ∧
    Inv p all todo (expire i q) (i+1) := by
  obtain ⟨ord,sub,keep,head⟩ := expire_ok v.order i
  have dom : ∀ j, Active all i j → ∃ y ∈ expire i q, beats p y.j j := by
    rintro j ⟨x,m,rfl,h⟩
    rcases v.cover i (by omega) _ m h with f|⟨y,mem,yr,b⟩
    · have := later _ f
      have := h.1
      omega
    · exact ⟨y,keep y mem yr,b⟩
  constructor
  · cases h : expire i q with
    | nil =>
      intro j live
      obtain ⟨y,ym,_⟩ := dom j live
      rw [h] at ym
      contradiction
    | cons a xs =>
      have am := sub a (by rw [h];simp)
      obtain ⟨a1,a2,_⟩ := v.old _ am
      refine ⟨⟨a,a1,rfl,a2,head _ _ h⟩,?_⟩
      intro j live
      obtain ⟨y,ym,b⟩ := dom _ live
      rw [h] at ym ord
      rcases List.mem_cons.mp ym with eq|mem
      · subst y; exact b
      · have lt : p a.j > p y.j := (List.pairwise_cons.mp ord).1 _ mem
        unfold beats at *
        omega
  · refine ⟨ord,v.future,v.pending,?_,?_⟩
    · intro x m
      obtain ⟨a,b,c⟩ := v.old _ (sub _ m)
      exact ⟨a,by omega,c⟩
    · intro k ik x m h
      rcases v.cover k (by omega) _ m h with f|⟨y,ym,yr,b⟩
      · exact Or.inl f
      · exact Or.inr ⟨y,keep _ ym (by omega),yr,b⟩

#print axioms trim_ok
#print axioms expire_ok
#print axioms enqueue_ok
#print axioms front_ok
end Round2
