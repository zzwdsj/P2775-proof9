import EntryCounts
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}

theorem Deep.depths {l u} (d : Deep T s l u)
    (valid : ∀ x∈s::(l++[u]), T.valid x) :
    T.dep u=T.dep s+l.length+1 ∧
    ∀ x∈s::(l++[u]), T.dep x≤T.dep u := by
  induction d with
  | @first u _ c =>
    have step := T.depth_step u (valid u (by simp)) c.1
    rw [c.2] at step
    simp [step]
  | @next p u a _ c _ ih =>
    have step := T.depth_step a (valid a (by simp)) c.1
    rw [c.2] at step
    have sub : ∀ x∈s::(p++[u]), T.valid x := by
      intro x hx
      apply valid
      simp at hx ⊢
      exact hx.imp_right (fun g => g.imp_right (fun h => Or.inl h))
    obtain ⟨eq,b⟩ := ih sub
    constructor
    · simp [step,eq,Nat.add_assoc]
    · intro x hx
      by_cases e : x=a
      · simp [e]
      have g := b x (by simpa [e] using hx)
      omega


theorem rear_limb {d H} (h : RearPrep T s A d y H p)
    (vs : T.valid s) (down : Descent T s d y) :
    ∃ a l, d=a::l ∧ T.cutTree.edge s a ∧ Inside T s a y ∧
      (∀ x∈d, Inside T s a x) ∧ (∀ x, ¬Inside T s a x → A x=H x) := by
  obtain ⟨a,l,rfl,e,out⟩ := h.unchanged
  have walk := h.walk
  have nd := (descent_simple down (Walk.valid_vertices walk vs)).1
  have ns := (List.nodup_cons.mp nd).1
  cases walk with
  | cons _ tail =>
    exact ⟨a,l,rfl,e,walk_stays_branch e tail (branch_self e.2.2) ns,
      all_in_branch e tail (branch_self e.2.2) ns,out⟩

def chainRegion (l : List Nat) (u : Nat) : Region := fun x => (l++[u]).contains x

theorem deep_counts {l u H} (d : Deep T s l u) (cy : Child T.par T.root u y)
    (h : RearPrep T s A (l++[u,y]) y H p)
    (vs : T.valid s) (va : ValidHoles T.cutTree A) :
    ∃ a r, l++[u,y]=a::r ∧ (∀ x, ¬Inside T s a x → A x=H x) ∧
    let Y := limb T u y
    let C := chainRegion l u
    let G := minusRegion (minusRegion (limb T s a) C) Y
    1 ≤ volume T H Y ∧ volume T H Y ≤ T.vertices.countP Y ∧
    volume T H G ≤ T.vertices.countP G ∧
    volume T H Y + volume T H G + blockedCount T A C =
      volume T A Y + volume T A G := by
  have down : Descent T s (l++[u,y]) y := by
    simpa [List.append_assoc] using d.down (.last cy)
  obtain ⟨a,r,eq,e,iy,inside,out⟩ := rear_limb h vs down
  have vv := Walk.valid_vertices h.walk vs
  have vy := vv y (by simp)
  have vu := vv u (by simp)
  have uy := child_edge T vu vy cy
  have short : ∀ x∈s::(l++[u]), x∈s::(l++[u,y]) := by
    intro x hx
    simp at hx ⊢
    exact hx.imp_right (fun g => g.imp_right (fun f => Or.inl f))
  have dep := (d.depths (fun x hx => vv x (short x hx))).2
  have dy := T.depth_step y vy cy.1
  rw [cy.2] at dy
  have outside : ∀ x∈s::(l++[u]), ¬Inside T u y x := by
    intro x hx i
    have byx : Branch T.safeCuts (T.par y) y x := by rw [cy.2]; exact i
    have anc := (child_branch T vy cy.1 (vv x (short x hx))).mp byx
    have := (ancestor_properties T (vv x (short x hx)) y anc).2.1
    have := dep x hx
    omega
  have C : ∀ x, chainRegion l u x=true → x∈l++[u,y] := by
    intro x hx
    simp [chainRegion] at hx
    simp
    exact hx.imp_right (fun g => Or.inl g)
  have sub : ∀ x, limb T u y x=true →
      minusRegion (limb T s a) (chainRegion l u) x=true := by
    intro x hx
    have i := limb_true.mp hx
    have av : T.cutTree.avoid s y x :=
      avoid_outside_branch T.cutTree.compatible (CutTree.edge_symm uy).2.2
        ((opposite_branch (CutTree.edge_symm uy).2.2 s).mp (outside s (.head _)))
        ((opposite_branch uy.2.2 y).mpr (branch_self uy.2.2))
        ((opposite_branch uy.2.2 x).mpr i)
    have b := limb_true.mpr ((branch_iff_of_avoid e av).mp iy)
    have no : chainRegion l u x=false := Bool.eq_false_iff.mpr fun g =>
      outside x (.tail _ (List.contains_iff_mem.mp g)) i
    simp [minusRegion,b,no]
  have bal := group_balance (h.conserve va e)
    (fun x hx => limb_true.mpr (inside x (C x hx)))
    (fun x hx => h.clear x (.tail _ (C x hx))) sub
  exact ⟨a,r,eq,out,List.countP_pos_iff.mpr ⟨y,vy,(Bool.and_eq_true _ _).mpr
    ⟨h.clear y (by simp),limb_true.mpr (branch_self uy.2.2)⟩⟩,
    volume_cap _ _ _,volume_cap _ _ _,bal⟩

#print axioms deep_counts
end P2775Temporal
