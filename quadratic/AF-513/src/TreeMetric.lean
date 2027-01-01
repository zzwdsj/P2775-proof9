import BridgeTrace
import BlockedDetour
import MonotoneReorder

namespace P2775Tree
abbrev Side := Nat→Bool

def sep (s : Side) (x y : Nat) : Nat := if s x=s y then 0 else 1
def dist (S : List Side) (x y : Nat) : Nat :=
  match S with
  | [] => 0
  | s::S => sep s x y + dist S x y

-- Edge cuts of a tree are compatible: two different edge cuts cannot
-- have all four intersections of their halves nonempty.
def Compatible (s t : Side) : Prop :=
  ¬(∃ a b c e : Nat,
    s a=false ∧ t a=false ∧
    s b=false ∧ t b=true ∧
    s c=true ∧ t c=false ∧
    s e=true ∧ t e=true)

def CompatibleCuts (S : List Side) : Prop :=
  ∀ s∈S, ∀ t∈S, Compatible s t

theorem dist_diag (S : List Side) (x : Nat) : dist S x x=0 := by
  induction S with
  | nil => rfl
  | cons s S ih => simp [dist,sep,ih]

theorem dist_symm (S : List Side) (x y : Nat) : dist S x y=dist S y x := by
  induction S with
  | nil => rfl
  | cons s S ih => simp [dist,sep,ih,eq_comm]

theorem sep_triangle (s : Side) (x y z : Nat) : sep s x z≤sep s x y+sep s y z := by
  unfold sep
  cases hx:s x <;> cases hy:s y <;> cases hz:s z <;> simp [hx,hy,hz]

theorem dist_triangle (S : List Side) (x y z : Nat) : dist S x z≤dist S x y+dist S y z := by
  induction S with
  | nil => simp [dist]
  | cons s S ih =>
    have h := sep_triangle s x y z
    simp only [dist]; omega

-- A single cut contributes either one common value to all three
-- pairings, or 0,2,2 in some order. If two cuts favour different
-- pairings, the cuts have four nonempty intersections.
def pairA (s : Side) (a b c e : Nat) := sep s a b+sep s c e
def pairB (s : Side) (a b c e : Nat) := sep s a c+sep s b e
def pairC (s : Side) (a b c e : Nat) := sep s a e+sep s b c

theorem cross_of_preferences {s t : Side} {a b c e : Nat}
    (h1 : pairB s a b c e < pairA s a b c e)
    (h2 : pairC t a b c e < pairA t a b c e) :
    ¬Compatible s t := by
  unfold pairA pairB sep at h1
  unfold pairA pairC sep at h2
  unfold Compatible
  cases ha:s a <;> cases hb:s b <;> cases hc:s c <;> cases he:s e <;>
    simp [ha,hb,hc,he] at h1 <;>
    cases hta:t a <;> cases htb:t b <;> cases htc:t c <;> cases hte:t e <;>
    simp [hta,htb,htc,hte] at h2
  · exact fun h=>h ⟨a,c,e,b,by simp_all⟩
  · exact fun h=>h ⟨c,a,b,e,by simp_all⟩
  · exact fun h=>h ⟨e,b,a,c,by simp_all⟩
  · exact fun h=>h ⟨b,e,c,a,by simp_all⟩

theorem le_pairB (S : List Side) (a b c e : Nat)
    (h : ∀ s∈S, pairA s a b c e≤pairB s a b c e) :
    dist S a b+dist S c e≤dist S a c+dist S b e := by
  induction S with
  | nil => simp [dist]
  | cons s S ih =>
    have h1 := h s (by simp)
    have h2 := ih (fun z hz=>h z (by simp [hz]))
    unfold pairA pairB at h1
    simp only [dist]; omega

theorem le_pairC (S : List Side) (a b c e : Nat)
    (h : ∀ s∈S, pairA s a b c e≤pairC s a b c e) :
    dist S a b+dist S c e≤dist S a e+dist S b c := by
  induction S with
  | nil => simp [dist]
  | cons s S ih =>
    have h1 := h s (by simp)
    have h2 := ih (fun z hz=>h z (by simp [hz]))
    unfold pairA pairC at h1
    simp only [dist]; omega

-- Four-point inequality derived from the actual list of compatible
-- cuts, not assumed as a separate metric axiom.
theorem four_point (S : List Side) (h : CompatibleCuts S) (a b c e : Nat) :
    dist S a b+dist S c e≤dist S a c+dist S b e ∨
    dist S a b+dist S c e≤dist S a e+dist S b c := by
  classical
  by_cases hb : ∃ s∈S, pairB s a b c e<pairA s a b c e
  · rcases hb with ⟨s,hs,hprefer⟩
    apply Or.inr
    apply le_pairC
    intro t ht
    by_cases hc : pairC t a b c e<pairA t a b c e
    · exact False.elim (cross_of_preferences hprefer hc (h s hs t ht))
    · omega
  · apply Or.inl
    apply le_pairB
    intro s hs
    have hn : ¬pairB s a b c e<pairA s a b c e := fun hc=>hb ⟨s,hs,hc⟩
    omega

-- Distances from the endpoints of a single unit edge differ by one
-- (the unique separating cut), including for vertices not on that edge.
theorem odd_metric (S : List Side) (a b x : Nat) :
    ∃ k, dist S a x+dist S b x=dist S a b+2*k := by
  induction S with
  | nil => exact ⟨0,rfl⟩
  | cons s S ih =>
    rcases ih with ⟨k,hk⟩
    unfold dist
    unfold sep
    cases ha:s a <;> cases hb:s b <;> cases hx:s x <;>
      simp [ha,hb,hx] <;> first | exact ⟨k,by omega⟩ | exact ⟨k+1,by omega⟩

theorem unit_difference {S : List Side} {a b : Nat} (h : dist S a b=1) (x : Nat) :
    dist S a x=dist S b x+1 ∨ dist S b x=dist S a x+1 := by
  rcases odd_metric S a b x with ⟨k,hk⟩
  have h1 := dist_triangle S a b x
  have h2 := dist_triangle S b a x
  rw [dist_symm S b a,h] at h2
  rw [h] at h1 hk
  omega

-- Branch at center v towards a neighbouring vertex z.
def Branch (S : List Side) (v z x : Nat) : Prop :=
  dist S v x=dist S z x+1
def Avoid (S : List Side) (r x y : Nat) : Prop :=
  dist S x y<dist S x r+dist S r y

theorem branch_self {S v z} (h : dist S v z=1) : Branch S v z z := by
  simp [Branch,h,dist_diag]
theorem center_not_branch (S : List Side) (v z : Nat) : ¬Branch S v z v := by
  simp [Branch,dist_diag]

theorem branch_disjoint {S : List Side} (hc : CompatibleCuts S)
    {v a b : Nat} (ha : dist S v a=1) (hb : dist S v b=1) (hab : 0<dist S a b) :
    ∀ x, Branch S v a x → ¬Branch S v b x := by
  intro x h1 h2
  unfold Branch at h1 h2
  have hf := four_point S hc v x a b
  rw [ha,hb,dist_symm S x a,dist_symm S x b] at hf
  omega

-- Every inside-to-outside distance goes through v exactly, and the
-- unit-cut parity supplies the missing direction of the equality.
theorem branch_distance {S : List Side} (hc : CompatibleCuts S)
    {v z : Nat} (h : dist S v z=1) {x y : Nat}
    (hx : Branch S v z x) (hy : ¬Branch S v z y) :
    dist S x y=dist S v x+dist S v y := by
  have hy' := (unit_difference h y).resolve_left hy
  unfold Branch at hx
  have hf := four_point S hc x v z y
  rw [dist_symm S x v,dist_symm S x z,h] at hf
  have ht := dist_triangle S x v y
  rw [dist_symm S x v] at ht
  omega

theorem endpoint_avoid {S r x y} (h : Avoid S r x y) : x≠r ∧ y≠r := by
  unfold Avoid at h
  constructor <;> intro he <;> subst r <;> simp [dist_diag] at h

theorem avoid_symm {S r x y} : Avoid S r x y ↔ Avoid S r y x := by
  unfold Avoid
  rw [dist_symm S y x,dist_symm S y r,dist_symm S r x,Nat.add_comm]

-- If r lies in the branch and both endpoints are outside, the path
-- cannot pass through r. Crucially this works when r is not the
-- immediate neighbour, as demanded by arbitrary straight segments.
theorem avoid_outside_branch {S : List Side} (hc : CompatibleCuts S)
    {v z r x y} (h : dist S v z=1) (hr : Branch S v z r)
    (hx : ¬Branch S v z x) (hy : ¬Branch S v z y) :
    Avoid S r x y := by
  have h1 := branch_distance hc h hr hx
  have h2 := branch_distance hc h hr hy
  have ht := dist_triangle S x v y
  rw [dist_symm S x v] at ht
  rw [dist_symm S r x] at h1
  unfold Branch at hr
  unfold Avoid
  omega

-- The near inequality needed to prepare a hole at side neighbour z.
theorem near_neighbour {S : List Side} (hc : CompatibleCuts S)
    {v z A x} (hz : dist S v z=1) (ha : dist S v A=1)
    (hx : ¬Branch S v z x) : dist S x A≤dist S x z := by
  have h1 := branch_distance hc hz (branch_self hz) hx
  have ht := dist_triangle S x v A
  rw [dist_symm S x v,ha] at ht
  rw [dist_symm S z x,hz] at h1
  omega

#print axioms four_point
#print axioms branch_distance
#print axioms avoid_outside_branch

def edgeSide (S : List Side) (a b : Nat) : Side :=
  fun x => decide (dist S b x=dist S a x+1)

theorem edgeSide_true (S : List Side) (a b x : Nat) :
    edgeSide S a b x=true ↔ Branch S b a x := by
  simp [edgeSide,Branch]

theorem edgeSide_false (S : List Side) (a b x : Nat) :
    edgeSide S a b x=false ↔ ¬Branch S b a x := by
  simp [edgeSide,Branch]

theorem opposite_branch {S a b} (h : dist S a b=1) (x : Nat) :
    ¬Branch S b a x ↔ Branch S a b x := by
  unfold Branch
  have hu := unit_difference h x
  omega

theorem cut_from_metric {S : List Side} (hc : CompatibleCuts S)
    {a b} (h : dist S a b=1) :
    P2775BridgeTrace.Cut (edgeSide S a b) a b (Avoid S) := by
  have h' : dist S b a=1 := (dist_symm S b a).trans h
  refine ⟨(edgeSide_true S a b a).2 (branch_self h'),
    (edgeSide_false S a b b).2 (center_not_branch S b a),?_,?_,?_⟩
  · intro r x y hr hav
    by_cases hx : Branch S b a x
    · by_cases hy : Branch S b a y
      · rw [(edgeSide_true S a b x).2 hx,(edgeSide_true S a b y).2 hy]
      · have hxb := branch_distance hc h' hx hy
        have hxa := branch_distance hc h ((opposite_branch h y).1 hy)
          (fun hn=>(opposite_branch h x).2 hn hx)
        rcases hr with rfl|rfl
        · unfold Avoid at hav
          rw [dist_symm S x r] at hav
          rw [dist_symm S y x] at hxa
        -- Derive the contradiction using the two center-distance formulas.
          omega
        · unfold Avoid at hav
          rw [dist_symm S x r] at hav
          omega
    · by_cases hy : Branch S b a y
      · have hxb := branch_distance hc h' hy hx
        have hxa := branch_distance hc h ((opposite_branch h x).1 hx)
          (fun hn=>(opposite_branch h y).2 hn hy)
        rcases hr with rfl|rfl
        · unfold Avoid at hav
          rw [dist_symm S x r] at hav
          omega
        · unfold Avoid at hav
          rw [dist_symm S x r,dist_symm S x y] at hav
          omega
      · rw [(edgeSide_false S a b x).2 hx,(edgeSide_false S a b y).2 hy]
  · intro x y hx hy
    exact avoid_outside_branch hc h' (branch_self h') ((edgeSide_false S a b x).1 hx)
      ((edgeSide_false S a b y).1 hy)
  · intro x y hx hy
    exact avoid_outside_branch hc h (branch_self h)
      (fun hh=>(opposite_branch h x).2 hh ((edgeSide_true S a b x).1 hx))
      (fun hh=>(opposite_branch h y).2 hh ((edgeSide_true S a b y).1 hy))

theorem fork_geometry {S : List Side} (hc : CompatibleCuts S)
    {v p z q p0 q0 : Nat}
    (hp : dist S v p=1) (hz : dist S v z=1) (hq : dist S v q=1)
    (hpz : 0<dist S p z) (hpq : 0<dist S p q) (hzq : 0<dist S z q)
    (hin : Branch S v p p0) (hout : Branch S v q q0) :
    P2775Staged.Geometry (Branch S v p) (Branch S v z) p0 z q0 (Avoid S) := by
  have dpz := branch_disjoint hc hp hz hpz
  have dpq := branch_disjoint hc hp hq hpq
  have dzq := branch_disjoint hc hz hq hzq
  refine ⟨hin,branch_self hz,fun h=>dpq _ h hout,fun h=>dzq _ h hout,
    dpz,?_,?_,?_⟩
  · intro x y hx hy; exact avoid_outside_branch hc hp hin hx hy
  · intro x y hx hy; exact avoid_outside_branch hc hz (branch_self hz) hx hy
  · intro x y hx hy
    exact avoid_outside_branch hc hq hout
      (fun h => hx.elim (fun hp=>dpq _ hp h) (fun hz=>dzq _ hz h))
      (fun h => hy.elim (fun hp=>dpq _ hp h) (fun hz=>dzq _ hz h))

theorem fork_entry_access {S : List Side} (hc : CompatibleCuts S)
    {v p z p0 A : Nat}
    (hp : dist S v p=1) (hz : dist S v z=1)
    (hpz : 0<dist S p z) (hin : Branch S v p p0)
    (hA : ¬Branch S v p A) :
    ∀ x, (Branch S v z x ∨ x=A) → x≠p0 ∧ z≠p0 ∧ Avoid S p0 x z := by
  have dpz := branch_disjoint hc hp hz hpz
  intro x hx
  have nx : ¬Branch S v p x := by
    intro h
    rcases hx with hz'|rfl
    · exact dpz _ h hz'
    · exact hA h
  have nz : ¬Branch S v p z := fun h=>dpz _ h (branch_self hz)
  have hAvoid := avoid_outside_branch hc hp hin nx nz
  exact ⟨(endpoint_avoid hAvoid).1,(endpoint_avoid hAvoid).2,hAvoid⟩

theorem fork_exit_access {S : List Side} (hc : CompatibleCuts S)
    {v q z q0 B : Nat}
    (hq : dist S v q=1) (hz : dist S v z=1)
    (hqz : 0<dist S q z) (hout : Branch S v q q0)
    (hB : ¬Branch S v q B) :
    ∀ x, (Branch S v z x ∨ x=B) → x≠q0 ∧ z≠q0 ∧ Avoid S q0 z x := by
  intro x hx
  rcases fork_entry_access hc hq hz hqz hout hB x hx with ⟨h1,h2,h3⟩
  exact ⟨h1,h2,avoid_symm.mp h3⟩

-- Region metric for the complement of the final outgoing branch.
-- The portal itself may be included in the discarded region since
-- the remaining robot trajectory never returns to the portal.
theorem portal_metric {S : List Side} (hc : CompatibleCuts S)
    {v q r : Nat} (hq : dist S v q=1) (hr : Branch S v q r) :
    P2775Discrepancy.RegionMetric (fun x=>¬Branch S v q x)
      (dist S v) (dist S) (Avoid S r) := by
  have through : ∀ x y, ¬Branch S v q x → Branch S v q y →
      dist S x y = dist S v x+dist S v y := by
    intro x y hx hy
    have h := branch_distance hc hq hy hx
    rw [dist_symm S y x,Nat.add_comm] at h
    exact h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u w hu hw
    have h1 := dist_triangle S v u w
    have h2 := dist_triangle S v w u
    rw [dist_symm S w u] at h2
    unfold P2775Discrepancy.gap
    omega
  · intro i j y hi hj hy
    have hy' : Branch S v q y := by
      unfold Branch at *
      by_cases h : dist S v y=dist S q y+1
      · exact h
      · exact False.elim (hy h)
    rw [through _ _ hj hy',through _ _ hi hy']
    unfold P2775Discrepancy.gap; omega
  · intro i j x hi hj hx
    have hx' : Branch S v q x := by
      unfold Branch at *
      by_cases h : dist S v x=dist S q x+1
      · exact h
      · exact False.elim (hx h)
    rw [dist_symm S x i,dist_symm S x j,through _ _ hi hx',through _ _ hj hx']
    unfold P2775Discrepancy.gap; omega
  · intro i j y hi hj hy hvalid
    have hy' : Branch S v q y := by
      unfold Branch at *
      by_cases h : dist S v y=dist S q y+1
      · exact h
      · exact False.elim (hy h)
    unfold Avoid at *
    rw [through _ _ hi hy',through _ _ hi hr] at hvalid
    rw [through _ _ hj hy',through _ _ hj hr]
    omega
  · intro i j x hi hj hx hvalid
    have hx' : Branch S v q x := by
      unfold Branch at *
      by_cases h : dist S v x=dist S q x+1
      · exact h
      · exact False.elim (hx h)
    unfold Avoid at *
    rw [dist_symm S x j,dist_symm S r j,through _ _ hj hx',through _ _ hj hr] at hvalid
    rw [dist_symm S x i,dist_symm S r i,through _ _ hi hx',through _ _ hi hr]
    omega

#print axioms cut_from_metric
#print axioms fork_geometry
#print axioms portal_metric
end P2775Tree
