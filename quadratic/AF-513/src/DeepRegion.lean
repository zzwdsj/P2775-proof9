import DeepCounts
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

def subtreeSide (T : RootedTree) (u : Nat) := limb T (T.par u) u

theorem subtreeSide_split (vu : T.valid u) (nu : u≠T.root) :
    subtreeSide T u x=true ↔ x=u ∨ ∃ b, T.valid b ∧ Child T.par T.root u b ∧ Inside T u b x := by
  have vp := T.parent_mem u vu nu
  have ep := child_edge T vp vu (show Child T.par T.root (T.par u) u from ⟨nu,rfl⟩)
  rw [subtreeSide,limb_true,show Inside T (T.par u) u x ↔ ¬Inside T u (T.par u) x from
    (opposite_branch ep.2.2 x).symm]
  constructor
  · intro out
    by_cases e : x=u
    · exact .inl e
    obtain ⟨b,eb,hb⟩ := branch_neighbour_exists T vu nu e
    refine .inr ⟨b,eb.2.1,?_,hb⟩
    exact (cut_edge_to_rooted T eb).2.2.resolve_left fun h => out (h.2.symm ▸ hb)
  · rintro (rfl|⟨b,vb,c,i⟩)
    · exact center_not_branch _ _ _
    exact branch_disjoint T.cutTree.compatible (child_edge T vu vb c).2.2
      (CutTree.edge_symm ep).2.2 (sep_valid (T:=T.cutTree) vb vp (child_not_parent T vu vb nu c)) x i

theorem subtreeSide_only (vu : T.valid u) (nu : u≠T.root)
    (va : T.valid a) (c : Child T.par T.root u a) (nf : ¬ForkAt T u a) :
    subtreeSide T u x=true ↔ x=u ∨ subtreeSide T a x=true := by
  rw [subtreeSide_split vu nu,subtreeSide,c.2,limb_true]
  apply or_congr_right
  constructor
  · rintro ⟨b,vb,cb,i⟩
    have e : b=a := Classical.byContradiction fun ne => nf ⟨b,vb,cb,ne⟩
    exact e ▸ i
  · exact fun i => ⟨a,va,c,i⟩

theorem Deep.region {l r q : List Nat} (d : Deep T s l u)
    (valid : ∀ z∈s::(l++[u]), T.valid z) (head : l++[u]++q=a::r) :
    limb T s a x=true ↔ x∈l ∨ subtreeSide T u x=true := by
  induction d generalizing q r with
  | @first u ne c =>
    simp at head
    obtain ⟨rfl,_⟩ := head
    simp [subtreeSide,c.2]
  | @next l u v d c nf ih =>
    have sub : ∀ z∈s::(l++[u]), T.valid z := by
      intro z hz
      apply valid
      simp at hz ⊢
      exact hz.imp_right (fun g => g.imp_right (fun h => Or.inl h))
    rw [ih sub (q:=[v]++q) (by simpa [List.append_assoc] using head),
      subtreeSide_only (sub u (by simp)) (approach_end d.approach).2 (valid v (by simp)) c nf]
    simp [or_assoc]

def peers (T : RootedTree) (u y x : Nat) :=
  ∃ b, T.valid b ∧ Child T.par T.root u b ∧ b≠y ∧ Inside T u b x

theorem Deep.peers_iff {l r : List Nat} (d : Deep T s l u)
    (valid : ∀ z∈s::(l++[u,y]), T.valid z) (head : l++[u,y]=a::r)
    (cy : Child T.par T.root u y) (vx : T.valid x) :
    minusRegion (minusRegion (limb T s a) (chainRegion l u)) (limb T u y) x=true ↔
      peers T u y x := by
  have sub : ∀ z∈s::(l++[u]), T.valid z := by
    intro z hz
    apply valid
    simp at hz ⊢
    exact hz.imp_right (fun g => g.imp_right (fun h => Or.inl h))
  have vu := sub u (by simp)
  have vy := valid y (by simp)
  have part := d.region (x:=x) sub (q:=[y]) (a:=a) (r:=r)
    (by simpa [List.append_assoc] using head)
  rw [subtreeSide_split vu (approach_end d.approach).2] at part
  simp only [minusRegion,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    chainRegion,List.contains_iff_mem,List.mem_append,List.mem_singleton,part,limb_true]
  constructor
  · rintro ⟨⟨h,no⟩,ny⟩
    rcases h with hl|e|⟨b,vb,c,i⟩
    · exact False.elim (no (.inl hl))
    · exact False.elim (no (.inr e))
    exact ⟨b,vb,c,fun eq => ny (eq ▸ i),i⟩
  · rintro ⟨b,vb,c,ne,i⟩
    refine ⟨⟨.inr (.inr ⟨b,vb,c,i⟩),?_⟩,
      branch_disjoint T.cutTree.compatible (child_edge T vu vb c).2.2 (child_edge T vu vy cy).2.2
        (sep_valid (T:=T.cutTree) vb vy ne) x i⟩
    intro h
    have le := (d.depths sub).2 x (.tail _ (List.mem_append.mpr (h.imp_right List.mem_singleton.mpr)))
    have anc := (child_branch T vb c.1 vx).mp (by rw [c.2]; exact i)
    have := (ancestor_properties T vx b anc).2.1
    have step := T.depth_step b vb c.1
    rw [c.2] at step
    omega

#print axioms Deep.peers_iff

theorem child_bill (vy : T.valid y) (cy : Child T.par T.root u y) :
    cutBill T A B (T.safeSide y) =
      net (volume T A (limb T u y)) (volume T B (limb T u y)) := by
  have eq : ∀ H, volume T H (T.safeSide y) = volume T H (limb T u y) := by
    intro H
    apply List.countP_congr
    intro z vz
    simp only [Bool.and_eq_true,safeSide_valid (T:=T) vz,RootedTree.side,
      List.contains_iff_mem,limb_true]
    rw [← cy.2]
    exact and_congr_right fun _ => (child_branch T vy cy.1 vz).symm
  unfold cutBill
  rw [eq,eq]

#print axioms child_bill

end P2775Temporal
