import Interface
namespace Bridge
open Audit Audit.Projection Round2

abbrev slope : Int := 1099511627776
def price (G : Int → Int) (g : Nat) := extend G 0 g slope

structure State where
  a : Int
  l : Int
  b : Int
  c : Int
  deriving Repr, DecidableEq

-- A request together with the immutable row and capacities looked up at i.
structure Req where
  i : Nat
  u : Int
  virt : Bool
  d : Int
  H : Int
  F : Int
  G : Int → Int
  W : Int → Int
  U : Int → Int
  cnt : Int → Nat
  g : Nat
  w : Nat
  holes : Int
  tasks : Int

def v (r : Req) := if r.virt then (r.u-32).toNat else 0
def s (r : Req) (x : State) := x.b-r.H-32
def rank (r : Req) (x : State) := r.cnt (clip 0 (r.g+r.w : Nat) (s r x))
def splitAt (r : Req) (x : State) : Int × Nat :=
  if r.virt then
    if rank r x ≥ v r then (price r.G r.g (s r x - v r),0)
    else (price r.U (r.g+r.w) (s r x) - r.W (v r), v r-rank r x)
  else (price r.G r.g (x.b-r.H-r.u),0)
def value (r : Req) (x : State) := x.c + (splitAt r x).1
def back (r : Req) (x : State) := (splitAt r x).2
def amount (r : Req) (x : State) (j : Nat) := x.b-r.H-(r.u-j)
def valid (r : Req) (x : State) (j : Nat) : Prop :=
  0 ≤ amount r x j ∧ amount r x j ≤ r.g
def trial (r : Req) (x : State) (j : Nat) : Int :=
  x.c + price r.G r.g (amount r x j) + r.W (v r-j : Nat) - r.W (v r)

def Word (z : Int) := -2147483648 ≤ z ∧ z ≤ 2147483647

-- Local obligations on the arrays, independent of the selected column.
structure Data (r : Req) (x : State) : Prop where
  pos : 0 < r.u
  ueq : r.virt = true → r.u = 32 + (v r : Int)
  size : v r ≤ r.w
  gc : KernelOn r.G 0 r.g slope
  wc : KernelOn r.W 0 r.w slope
  cw : Word x.c
  gw : ∀ t : Int, 0 ≤ t → t ≤ r.g → Word (r.G t)
  ww : ∀ t : Int, 0 ≤ t → t ≤ r.w → Word (r.W t)
  merged : r.virt = true →
    Earliest (cost (price r.G r.g) (price r.W r.w) (s r x)) r.w (rank r x) ∧
    price r.U (r.g+r.w) (s r x) =
      cost (price r.G r.g) (price r.W r.w) (s r x) (rank r x)

variable {r : Req} {x y : State} {j : Nat}

theorem shift_bound (r : Req) (x : State) : back r x ≤ v r := by
  unfold back splitAt
  split
  · split <;> dsimp <;> omega
  · exact Nat.zero_le _

theorem projected (h : Data r x) :
    value r x = trial r x (back r x) ∧
    ∀ j, j ≤ v r → value r x ≤ trial r x j ∧ (value r x = trial r x j → j ≤ back r x) := by
  by_cases b : r.virt = true
  · obtain ⟨e,u⟩ := h.merged b
    have z := project (ext_convex h.gc) (ext_convex h.wc) (s r x) e h.size _ u
    let f := fun j : Nat => cost (price r.G r.g) (price r.W r.w) (s r x) (v r-j) -
      price r.W r.w (v r)
    have tr : ∀ j, j ≤ v r → trial r x j = x.c + f j := by
      intro j hj
      have ue := h.ueq b
      have eq : amount r x j = s r x - (↑(v r-j):Int) := by unfold amount s; omega
      unfold trial f cost
      rw [eq,show price r.W r.w (v r) = r.W (v r) from ext_inside (by omega) (by have := h.size; omega),
        show price r.W r.w (v r-j : Nat) = r.W (v r-j : Nat) from
          ext_inside (by omega) (by have := h.size; omega)]
      omega
    have pw : price r.W r.w (v r) = r.W (v r) := ext_inside (by omega) (by have := h.size; omega)
    have eq : (splitAt r x).1 = f (back r x) ∧ ∀ j, j ≤ v r →
        (splitAt r x).1 ≤ f j ∧ ((splitAt r x).1 = f j → j ≤ back r x) := by
      unfold back splitAt
      rw [if_pos b]
      dsimp only at z
      change (if rank r x ≥ v r then price r.G r.g (s r x - v r) else
        price r.U (r.g+r.w) (s r x) - price r.W r.w (v r)) =
        f (if rank r x ≥ v r then 0 else v r-rank r x) ∧ _ at z
      by_cases k : rank r x ≥ v r
      · simp only [k,if_true] at z ⊢
        exact z
      · simp only [k,if_false] at z ⊢
        rw [← pw]
        exact z
    unfold value
    refine ⟨by rw [tr _ (shift_bound r x),eq.1],?_⟩
    intro j hj
    rw [tr _ hj]
    have := eq.2 j hj
    omega
  · have h0 : v r = 0 := by simp [v,b]
    have z : back r x = 0 := by simp [back,splitAt,b]
    have e : value r x = trial r x 0 := by simp [value,splitAt,b,trial,amount]
    rw [z]
    refine ⟨e,?_⟩
    intro j hj
    have : j=0 := by omega
    subst j; omega

theorem gap (a : Data r x) (b : Data r y) (hj : j ≤ v r) (ok : valid r x j)
    (bad : ¬ valid r y (back r y)) : value r x + 3 < value r y := by
  have le := ((projected a).2 j hj).1
  rw [(projected b).1]
  let t := amount r y (back r y)
  let z := clip 0 r.g t
  have hz : 0 ≤ z ∧ z ≤ r.g := by unfold z clip; omega
  have dist : 1 ≤ max (z-t) (t-z) := by
    unfold valid at bad
    unfold t at *
    omega
  have size := a.size
  have gx := a.gw _ ok.1 ok.2
  have gy := b.gw _ hz.1 hz.2
  have wx := a.ww (v r-j : Nat) (by omega) (by omega)
  have wy := b.ww (v r-back r y : Nat) (by omega) (by omega)
  have cx := a.cw
  have cy := b.cw
  unfold Word at *
  unfold trial at le ⊢
  rw [show price r.G r.g (amount r x j) = r.G (amount r x j) from ext_inside ok.1 ok.2] at le
  change value r x + 3 < y.c + (r.G z + 1099511627776 * max (z-t) (t-z)) +
    r.W (v r-back r y : Nat) - r.W (v r)
  omega

def realCost (r : Req) (x : State) :=
  x.c + r.d*(x.a+x.l+(r.u-back r x)) + r.F + r.G (amount r x (back r x))

theorem fee_identity (h : Data r x) (ok : valid r x (back r x)) (fee : Int) :
    realCost r x + fee + r.d*back r x - (r.W (v r) - r.W (v r-back r x : Nat)) =
      value r x + r.d*(x.a+x.l+r.u) + r.F + fee := by
  rw [(projected h).1]
  unfold trial realCost
  rw [show price r.G r.g (amount r x (back r x)) = r.G (amount r x (back r x))
        from ext_inside ok.1 ok.2]
  exact Audit.Projection.fee _ _ _ _ _ _ _ _ _ _

#print axioms shift_bound
#print axioms projected
#print axioms gap
#print axioms fee_identity
end Bridge
