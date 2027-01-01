import ResidualPath
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j : Nat} {A B : Holes} {p : PairList Nat}

def interior (T : RootedTree) (u y : Nat) := minusRegion (limb T u y) (· == y)
def siblings (T : RootedTree) (u y : Nat) := peer0 T u (T.par u) y

theorem omit_anchor (T : RootedTree) (R : Region) (y i j : Nat) :
    groupToll T (minusRegion R (· == y)) y i j = groupToll T R y i j := by
  by_cases a : i=y
  · subst i
    cases h : R y <;> cases k : R j <;> by_cases b : j=y <;>
      simp_all [groupToll,minusRegion,CutTree.distance,dist_diag]
  by_cases b : j=y
  · subst j
    cases h : R y <;> cases k : R i <;>
      simp [groupToll,minusRegion,a,h,k,CutTree.distance,dist_diag,dist_symm _ i y]
  simp [groupToll,minusRegion,a,b]

theorem back_anc (vu : T.valid u) (nu : u≠T.root) (vx : T.valid x) :
    back T u (T.par u) x=true ↔ u∈T.anc x := by
  have e := child_edge T (T.parent_mem u vu nu) vu
    (show Child T.par T.root (T.par u) u from ⟨nu,rfl⟩)
  simp only [back,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,limb_true]
  exact (opposite_branch e.2.2 x).trans (child_branch T vu nu vx)


theorem fork_metric (e : T.cutTree.edge u y) :
    T.cutTree.distance i j = sep (limb T u y) i j +
      groupToll T (fun z => !limb T u y z) u i j +
      groupToll T (interior T u y) y i j := by
  rw [interior,omit_anchor]
  cases hi : limb T u y i <;> cases hj : limb T u y j
  · simp [sep,groupToll,hi,hj]
  · have b := limb_true.mp hj
    have d := branch_distance T.cutTree.compatible e.2.2 b
      (mt limb_true.mpr (Bool.eq_false_iff.mp hi))
    change dist T.cutTree.cuts u j = dist T.cutTree.cuts y j + 1 at b
    simp only [CutTree.distance,dist_symm _ i j,d,b,groupToll,sep,hi,hj]
    simp
    omega
  · have b := limb_true.mp hi
    have d := branch_distance T.cutTree.compatible e.2.2 b
      (mt limb_true.mpr (Bool.eq_false_iff.mp hj))
    change dist T.cutTree.cuts u i = dist T.cutTree.cuts y i + 1 at b
    simp only [CutTree.distance,d,b,groupToll,sep,hi,hj]
    simp
    omega
  · simp [sep,groupToll,hi,hj]


theorem Stem.below_tolls {l} (h : Stem T s l u) (nu : u≠T.root)
    (vy : T.valid y) (cy : Child T.par T.root u y) (vi : T.valid i) (vj : T.valid j)
    (ai : u∈T.anc i) (aj : u∈T.anc j) :
    residual T (l++[y]) i j = groupToll T (siblings T u y) u i j +
      groupToll T (interior T u y) y i j := by
  have vu := h.valid _ h.last
  have fee := fork_metric (i:=i) (j:=j) (child_edge T vu vy cy)
  rw [h.split vy cy vi vj ai aj,Nat.add_assoc] at fee
  have eq : groupToll T (siblings T u y) u i j =
      groupToll T (fun z => !limb T u y z) u i j := by
    rw [← omit_anchor T (fun z => !limb T u y z) u i j]
    simp [siblings,peer0,minusRegion,groupToll,(back_anc vu nu vi).mpr ai,
      (back_anc vu nu vj).mpr aj,Bool.and_comm]
  rw [eq]
  exact Nat.add_left_cancel fee

#print axioms Stem.below_tolls

theorem Stem.off {l} (h : Stem T s l u) (nu : u≠T.root)
    (vy : T.valid y) (cy : Child T.par T.root u y) (hz : x∈s::l)
    (le : T.dep s ≤ T.dep u) :
    siblings T u y x=false ∧ limb T u y x=false := by
  have vx := h.valid x hz
  have vu := h.valid _ h.last
  have bound : T.dep x ≤ T.dep u := by
    rcases List.mem_cons.mp hz with rfl|g
    · exact le
    exact (ancestor_properties T vu x (h.above x g).2).2.1
  constructor
  · apply Bool.eq_false_iff.mpr
    simp only [siblings,peer0,minusRegion,Bool.and_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,beq_iff_eq,back_anc vu nu vx]
    rintro ⟨⟨anc,ne⟩,_⟩
    obtain ⟨_,b,eq,_⟩ := ancestor_properties T vx u anc
    exact ne (eq (by omega)).symm
  · apply Bool.eq_false_iff.mpr
    intro g
    have dy := T.depth_step y vy cy.1
    have a := (child_branch T vy cy.1 vx).mp (by rw [cy.2]; exact limb_true.mp g)
    have := (ancestor_properties T vx y a).2.1
    rw [cy.2] at dy
    omega

theorem Stem.pair_tolls {l} (h : Stem T s l u) (nu : u≠T.root)
    (vy : T.valid y) (cy : Child T.par T.root u y) (le : T.dep s ≤ T.dep u)
    (vi : T.valid i) (vj : T.valid j) (ai : u∈T.anc i)
    (aj : j∈s::l ∨ u∈T.anc j) :
    residual T (l++[y]) i j = groupToll T (siblings T u y) u i j +
      groupToll T (interior T u y) y i j := by
  rcases aj with g|g
  · have a := h.off nu vy cy g le
    have b := h.off nu vy cy h.last le
    rw [h.collapse g,h.below_tolls nu vy cy vi (h.valid _ h.last) ai (T.anc_self u)]
    simp [groupToll,interior,minusRegion,a.1,a.2,b.1,b.2]
  exact h.below_tolls nu vy cy vi vj ai g

#print axioms Stem.pair_tolls

theorem Stem.inner_tolls {l} (h : Stem T s l u) (nu : u≠T.root)
    (vy : T.valid y) (cy : Child T.par T.root u y) (le : T.dep s ≤ T.dep u)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (clear : ∀ z∈s::l, B z=true) (del : Delta A B p)
    (fee : cost T.cutTree.distance p = totalBill T A B)
    (loc : ∀ z, A z≠B z → z∈s::l ∨ u∈T.anc z) :
    innerBill T A B (l++[y]) = cost (groupToll T (siblings T u y) u) p +
      cost (groupToll T (interior T u y) y) p := by
  rw [← del.residual_cost va vb fee]
  have eq : ∀ e∈p, residual T (l++[y]) e.1 e.2 =
      groupToll T (siblings T u y) u e.1 e.2 + groupToll T (interior T u y) y e.1 e.2 := by
    intro e he
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := del.ends he
    apply h.pair_tolls nu vy cy le (va _ a) (vb _ d)
    · exact (loc _ (by rw [a,b]; decide)).resolve_left fun g => by
        have := clear _ g
        exact Bool.noConfusion (b.symm.trans this)
    · exact loc _ (by rw [c,d]; decide)
  clear del fee
  induction p with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨i,j⟩ := e
    have a := eq (i,j) (.head _)
    have b := ih fun z hz => eq z (.tail _ hz)
    simp only [cost] at a ⊢
    omega

#print axioms Stem.inner_tolls
end P2775Temporal

