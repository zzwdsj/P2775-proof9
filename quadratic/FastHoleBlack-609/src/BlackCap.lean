import Std
import Std.Tactic

namespace BlackCap
structure State where
  a : Int
  l : Int
  b : Int
  deriving Repr
def State.k (s : State) := s.a + s.l

structure Choice where
  h : Int
  m : Int
  x : Int
  y : Int
  z : Bool
  deriving Repr
def Choice.park (c : Choice) : Int := if c.z then 1 else 0
def Choice.black (c : Choice) : Int := 1-c.h
def Choice.supply (c : Choice) : Int := c.m+c.y
def Choice.unlocked (s : State) (c : Choice) : Int :=
  if c.z then s.l else 0
def Choice.debt (s : State) (c : Choice) : Int :=
  s.b+1+c.park-c.x-c.h-c.m
def Choice.next (s : State) (c : Choice) : State :=
  ⟨s.a-c.x+c.unlocked s+max 0 (-c.debt s),
   s.l-c.unlocked s+c.y,
   max 0 (c.debt s)⟩
def Well (s : State) := 0≤s.a ∧ 0≤s.l ∧ 0≤s.b
def Legal (s : State) (c : Choice) :=
  0≤c.h ∧ c.h≤1 ∧ 0≤c.m ∧ 0≤c.x ∧ c.x≤s.a ∧
  c.x≤1+c.park ∧ 0≤c.y ∧ c.y≤1+c.park ∧ (c.z=true → 2≤s.l)

theorem step_well {s c} (hs : Well s) (hc : Legal s c) : Well (c.next s) := by
  rcases hs with ⟨ha,hl,hb⟩
  rcases hc with ⟨hh,hH,hm,hx,hX,hN,hy,hY,hZ⟩
  unfold Well Choice.next
  cases hz : c.z <;> simp [Choice.unlocked,hz] <;> omega

theorem step_net (s : State) (c : Choice) :
    (c.next s).k-(c.next s).b = s.k-s.b+c.supply-c.black-c.park := by
  simp only [Choice.next, State.k, Choice.supply, Choice.black, Choice.debt]
  omega

theorem step_lock {s c} (hc : Legal s c) :
    (c.next s).l + 2*c.park ≤ s.l+c.y := by
  rcases hc with ⟨_,_,_,_,_,_,_,_,hZ⟩
  cases hz : c.z <;> simp [Choice.next, Choice.unlocked, Choice.park,hz]
  have := hZ hz
  omega

theorem step_k {s c} (hs : Well s) (hc : Legal s c) :
    (c.next s).k ≤ s.k+c.supply := by
  rcases hs with ⟨ha,hl,hb⟩
  rcases hc with ⟨hh,hH,hm,hx,hX,hN,hy,hY,hZ⟩
  unfold Choice.next State.k Choice.supply Choice.debt
  cases hz : c.z <;> simp [Choice.park,hz] <;> omega

theorem step_b {s c} (hs : Well s) (hc : Legal s c) :
    (c.next s).b ≤ s.b+c.black+c.park := by
  rcases hs with ⟨ha,hl,hb⟩
  rcases hc with ⟨hh,hH,hm,hx,hX,hN,hy,hY,hZ⟩
  unfold Choice.next Choice.black Choice.debt
  cases hz : c.z <;> simp [Choice.park,hz] <;> omega

inductive Run : State → List Choice → State → Prop
  | nil (s : State) : Run s [] s
  | cons {s t c cs} : Legal s c → Run (c.next s) cs t → Run s (c::cs) t

def supply : List Choice → Int
  | [] => 0
  | c::cs => c.supply+supply cs
def black : List Choice → Int
  | [] => 0
  | c::cs => c.black+black cs
def parks : List Choice → Int
  | [] => 0
  | c::cs => c.park+parks cs
def releases : List Choice → Int
  | [] => 0
  | c::cs => c.y+releases cs

theorem book {s t cs} (r : Run s cs t) (hs : Well s) :
    Well t ∧ 0≤black cs ∧ 0≤parks cs ∧ 0≤releases cs ∧
    releases cs≤supply cs ∧
    t.k-t.b=s.k-s.b+supply cs-black cs-parks cs ∧
    t.l+2*parks cs≤s.l+releases cs ∧
    t.k≤s.k+supply cs ∧ t.b≤s.b+black cs+parks cs := by
  induction r with
  | nil s =>
    simp [supply,black,parks,releases,hs]
  | @cons s t c cs hc rr ih =>
    have hn := step_well hs hc
    rcases ih hn with ⟨ht, hB,hP,hR,hRS,hnet,hlock,hk,hb⟩
    have sn := step_net s c
    have sl := step_lock hc
    have sk := step_k hs hc
    have sb := step_b hs hc
    rcases hc with ⟨hh,hH,hm,hx,hX,hN,hy,hY,hZ⟩
    simp only [supply,black,parks,releases]
    constructor
    · exact ht
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals unfold Choice.black Choice.supply at *
    all_goals try omega
    · cases hz : c.z <;> simp [Choice.park,hz] at * <;> omega

def zero : State := ⟨0,0,0⟩

-- Exact cap for ANY prefix of a legal terminal trace. B excludes the
-- robot's start and includes the terminal center; s.b is entrance debt.
theorem prefix_cap {s u ps qs} (rp : Run s ps u) (rs : Run u qs zero)
    (hs : Well s) :
    u.k≤2*(black ps+black qs+s.b) ∧
    u.b≤2*(black ps+black qs+s.b) ∧
    parks ps+parks qs≤black ps+black qs+s.b := by
  rcases book rp hs with ⟨hu,hBp,hPp,hRp,hSp,hnetp,hLp,hkp,hbp⟩
  rcases book rs hu with ⟨hz,hBq,hPq,hRq,hSq,hnetq,hLq,hkq,hbq⟩
  have hks : s.l≤s.k := by
    unfold State.k
    exact Int.le_add_of_nonneg_left hs.1
  change 0-0=u.k-u.b+supply qs-black qs-parks qs at hnetq
  change 0+2*parks qs≤u.l+releases qs at hLq
  omega

theorem arbitrary_start_cap {s u ps qs} (rp : Run s ps u)
    (rs : Run u qs zero) (hs : Well s) (hb : s.b≤2) :
    u.k≤2*(black ps+black qs)+4 ∧ u.b≤2*(black ps+black qs)+4 := by
  have := prefix_cap rp rs hs
  omega

theorem leaf_start_cap {s u ps qs} (rp : Run s ps u)
    (rs : Run u qs zero) (hs : Well s) (hb : s.b=0) :
    u.k≤2*(black ps+black qs) ∧ u.b≤2*(black ps+black qs) := by
  have := prefix_cap rp rs hs
  omega

#print axioms step_net
#print axioms book
#print axioms prefix_cap
#print axioms arbitrary_start_cap
#print axioms leaf_start_cap
end BlackCap

