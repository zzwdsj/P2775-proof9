import JointBoard
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j : Nat} {A B : Holes} {p : PairList Nat}

theorem below_back (vu : T.valid u) (nu : u≠T.root) (vy : T.valid y)
    (cy : Child T.par T.root u y) (hx : limb T u y x=true) :
    back T u (T.par u) x=true ∧ x≠u := by
  have vp := T.parent_mem u vu nu
  have ep := child_edge T vp vu (show Child T.par T.root (T.par u) u from ⟨nu,rfl⟩)
  have i := limb_true.mp hx
  have out := branch_disjoint T.cutTree.compatible (child_edge T vu vy cy).2.2
    (CutTree.edge_symm ep).2.2 (sep_valid (T:=T.cutTree) vy vp (child_not_parent T vu vy nu cy)) x i
  exact ⟨by simp [back,Bool.eq_false_iff.mpr (mt limb_true.mp out)],
    fun eq => center_not_branch _ _ _ (eq ▸ i)⟩

theorem shallow_layout (vu : T.valid u) (nu : u≠T.root) (vy : T.valid y)
    (cy : Child T.par T.root u y) : Layout T (back T u (T.par u)) (· == u) u y := by
  refine ⟨?_,⟨vy,limb_true.mpr (branch_self (child_edge T vu vy cy).2.2)⟩,?_,fun _ _ => rfl⟩
  · intro z hz
    obtain rfl := beq_iff_eq.mp hz
    exact ⟨vu,(back_anc vu nu vu).mpr (T.anc_self _)⟩
  · intro z hz
    obtain ⟨b,ne⟩ := below_back vu nu vy cy hz
    simp [minusRegion,b,ne]

theorem Deep.layout {l r} (d : Deep T s l u)
    (v : ∀ z∈s::(l++[u,y]), T.valid z) (head : l++[u,y]=a::r)
    (cy : Child T.par T.root u y) :
    Layout T (limb T s a) (chainRegion l u) u y := by
  have vv : ∀ z∈s::(l++[u]), T.valid z := by
    intro z hz
    apply v
    simp at hz ⊢
    exact hz.imp_right (fun g => g.imp_right (fun f => Or.inl f))
  have vu := vv u (by simp)
  have vy := v y (by simp)
  have nu := (approach_end d.approach).2
  have ep := child_edge T (T.parent_mem u vu nu) vu
    (show Child T.par T.root (T.par u) u from ⟨nu,rfl⟩)
  have region : ∀ z, limb T s a z=true ↔ z∈l ∨ back T u (T.par u) z=true := by
    intro z
    rw [d.region vv (q:=[y]) (r:=r) (by simpa using head)]
    apply or_congr_right
    simp only [subtreeSide,back,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,limb_true]
    exact (opposite_branch ep.2.2 z).symm
  have off : ∀ z, chainRegion l u z=true →
      siblings T u y z=false ∧ limb T u y z=false := fun z hz =>
    (d.stem vv).off nu vy cy (.tail _ (List.contains_iff_mem.mp hz))
      ((d.depths vv).2 _ (.head _))
  refine ⟨?_,⟨vy,limb_true.mpr (branch_self (child_edge T vu vy cy).2.2)⟩,?_,?_⟩
  · intro z hz
    refine ⟨vv z (.tail _ (List.contains_iff_mem.mp hz)),(region z).mpr ?_⟩
    simp only [chainRegion,List.contains_iff_mem,List.mem_append,List.mem_singleton] at hz
    rcases hz with g|g
    · exact .inl g
    subst z
    exact .inr ((back_anc vu nu vu).mpr (T.anc_self _))
  · intro z hz
    have b := (region z).mpr (.inr (below_back vu nu vy cy hz).1)
    have no : chainRegion l u z=false := Bool.eq_false_iff.mpr fun c =>
      Bool.noConfusion (hz.symm.trans (off z c).2)
    simp [minusRegion,b,no]
  · intro z _
    by_cases c : chainRegion l u z=true
    · simp [minusRegion,c,(off z c).1]
    have no := Bool.eq_false_iff.mpr c
    simp [chainRegion] at c
    apply Bool.eq_iff_iff.mpr
    simp [siblings,peer0,minusRegion,no,region,c.1,c.2]

#print axioms shallow_layout
#print axioms Deep.layout
end P2775Temporal

