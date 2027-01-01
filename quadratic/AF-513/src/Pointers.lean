import BatchRows
namespace Rows
open Bridge

abbrev Vec := List Int
def item (a : Vec) (i : Nat) : Int := a[i]?.getD 0
def Sorted (a : Vec) := ∀ i j, i ≤ j → j < a.length → item a i ≤ item a j

-- Indices stored explicitly. G,W have logical sizes p+1,q+1. U,cnt have p+q+1.
structure Tape where
  p : Nat
  q : Nat
  G : Nat → Int
  W : Nat → Int
  U : Nat → Int
  cnt : Nat → Nat

def put {α : Type} (f : Nat → α) (i : Nat) (v : α) := fun j => if j=i then v else f j
def start : Tape := ⟨0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
def takeG (t : Tape) (x : Int) : Tape :=
  ⟨t.p+1,t.q,put t.G (t.p+1) (t.G t.p+x),t.W,
    put t.U (t.p+t.q+1) (t.U (t.p+t.q)+x),put t.cnt (t.p+t.q+1) t.q⟩
def takeW (t : Tape) (x : Int) : Tape :=
  ⟨t.p,t.q+1,t.G,put t.W (t.q+1) (t.W t.q+x),
    put t.U (t.p+t.q+1) (t.U (t.p+t.q)+x),put t.cnt (t.p+t.q+1) (t.q+1)⟩

def step (a b : Vec) (o : Int) (t : Tape) : Tape :=
  if t.q = b.length ∨ (t.p < a.length ∧ item a t.p ≤ item b t.q)
  then takeG t (item a t.p-o) else takeW t (item b t.q-o)
def loop (a b : Vec) (o : Int) : Nat → Tape
  | 0 => start
  | n+1 => step a b o (loop a b o n)
def build (a b : Vec) (o : Int) := loop a b o (a.length+b.length)

structure Cut (a b : Vec) (p q : Nat) : Prop where
  old : p ≤ a.length
  new : q ≤ b.length
  left : 0 < q → p < a.length → item b (q-1) < item a p
  right : q < b.length → 0 < p → item a (p-1) ≤ item b q

variable {a b : Vec} {p q : Nat}
theorem old_step (sa : Sorted a) (h : Cut a b p q) (more : p+q < a.length+b.length)
    (pick : q=b.length ∨ (p < a.length ∧ item a p ≤ item b q)) :
    p < a.length ∧ Cut a b (p+1) q := by
  have x := h.old
  have y := h.new
  have lt : p < a.length := by omega
  refine ⟨lt,lt,y,?_,?_⟩
  · intro pos bound
    exact Int.lt_of_lt_of_le (h.left pos lt) (sa p (p+1) (by omega) bound)
  · intro bound _
    rw [Nat.add_sub_cancel]
    omega

theorem new_step (sb : Sorted b) (h : Cut a b p q)
    (pick : ¬(q=b.length ∨ (p < a.length ∧ item a p ≤ item b q))) :
    q < b.length ∧ Cut a b p (q+1) := by
  have := h.new
  have lt : q < b.length := by omega
  refine ⟨lt,h.old,lt,?_,?_⟩
  · intro _ bound
    rw [Nat.add_sub_cancel]
    omega
  · intro bound pos
    exact Int.le_trans (h.right lt pos) (sb q (q+1) (by omega) bound)

def pref (a : Vec) (o : Int) : Nat → Int
  | 0 => 0
  | i+1 => pref a o i + (item a i-o)

def Record (a b : Vec) (o : Int) (t : Tape) (i : Nat) :=
  ∃ p, p+t.cnt i=i ∧ Cut a b p (t.cnt i) ∧ t.U i = pref a o p + pref b o (t.cnt i)

structure Inv (a b : Vec) (o : Int) (n : Nat) (t : Tape) : Prop where
  size : t.p+t.q=n
  cut : Cut a b t.p t.q
  g : ∀ i, i ≤ t.p → t.G i = pref a o i
  w : ∀ i, i ≤ t.q → t.W i = pref b o i
  tail : t.U n = pref a o t.p + pref b o t.q
  all : ∀ i, i ≤ n → Record a b o t i

theorem loop_ok (sa : Sorted a) (sb : Sorted b) (o : Int) (n : Nat)
    (bound : n ≤ a.length+b.length) : Inv a b o n (loop a b o n) := by
  induction n with
  | zero =>
    have z : Cut a b 0 0 := ⟨by omega,by omega,by intros;omega,by intros;omega⟩
    refine ⟨rfl,z,?_,?_,rfl,?_⟩
    · intro i h; have : i=0 := Nat.eq_zero_of_le_zero h; subst i; rfl
    · intro i h; have : i=0 := Nat.eq_zero_of_le_zero h; subst i; rfl
    · intro i h; have : i=0 := by omega
      subst i; exact ⟨0,rfl,z,rfl⟩
  | succ n ih =>
    let t := loop a b o n
    have h : Inv a b o n t := ih (by omega)
    have e := h.size
    change Inv a b o (n+1) (step a b o t)
    unfold step
    split
    next pick =>
      obtain ⟨_,c⟩ := old_step sa h.cut (by omega) pick
      refine ⟨by dsimp [takeG];omega,c,?_,h.w,?_,?_⟩
      · intro i hi
        change i ≤ t.p+1 at hi
        by_cases f : i=t.p+1
        · subst i; simp [takeG,put,h.g _ (Nat.le_refl _),pref]
        · simp [takeG,put,f,h.g i (by omega)]
      · simp [takeG,put,e,h.tail,pref];omega
      · intro i hi
        by_cases f : i=n+1
        · subst i
          refine ⟨t.p+1,?_,?_,?_⟩
          · simp [takeG,put,e];omega
          · simpa [takeG,put,e] using c
          · simp [takeG,put,e,h.tail,pref];omega
        · simpa [Record,takeG,put,e,f] using h.all i (by omega)
    next pick =>
      obtain ⟨_,c⟩ := new_step sb h.cut pick
      refine ⟨by dsimp [takeW];omega,c,h.g,?_,?_,?_⟩
      · intro i hi
        change i ≤ t.q+1 at hi
        by_cases f : i=t.q+1
        · subst i; simp [takeW,put,h.w _ (Nat.le_refl _),pref]
        · simp [takeW,put,f,h.w i (by omega)]
      · simp [takeW,put,e,h.tail,pref];omega
      · intro i hi
        by_cases f : i=n+1
        · subst i
          refine ⟨t.p,?_,?_,?_⟩
          · simp [takeW,put,e];omega
          · simpa [takeW,put,e] using c
          · simp [takeW,put,e,h.tail,pref];omega
        · simpa [Record,takeW,put,e,f] using h.all i (by omega)

#print axioms old_step
#print axioms new_step
#print axioms loop_ok
end Rows
