import BlockedProbe
namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global P2775Grammar P2775Matching P2775Local

theorem root_in_parent_branch (T : RootedTree) {v q}
    (hv : T.valid v) (hnv : v≠T.root) (hp : T.par v=q) :
    Branch T.safeCuts v q T.root := by
  have e : T.cutTree.edge q v := by rw [←hp]; exact child_edge T (T.parent_mem v hv hnv) hv ⟨hnv,rfl⟩
  apply (opposite_branch (CutTree.edge_symm e).2.2 T.root).1
  change ¬Branch T.safeCuts q v T.root
  rw [←hp,child_branch T hv hnv T.root_mem,T.anc_root]
  simp [hnv]

theorem discarded_valid (T : RootedTree) {v q x}
    (hv : T.valid v) (hnv : v≠T.root) (hp : T.par v=q)
    (inside : ¬Branch T.safeCuts v q x) :
    T.valid x := by
  by_cases h : T.valid x
  · exact h
  · have hroot := root_in_parent_branch T hv hnv hp
    have h1 : dist T.safeCuts v x=dist T.safeCuts v T.root := by
      rw [dist_symm T.safeCuts v x,invalid_distance_to_root T h,dist_symm T.safeCuts T.root v]
    have h2 : dist T.safeCuts q x=dist T.safeCuts q T.root := by
      rw [dist_symm T.safeCuts q x,invalid_distance_to_root T h,dist_symm T.safeCuts T.root q]
    unfold Branch at *
    rw [h1,h2] at inside
    exact False.elim (inside hroot)

theorem guard_portal (T : RootedTree) {limit v q r} (hv : T.valid v) (hnv : v≠T.root)
    (hp : T.par v=q) (hr : Branch T.safeCuts v q r) :
    P2775Discrepancy.RegionMetric (fun x=>¬Branch T.safeCuts v q x)
      (dist T.safeCuts v) (Guard T limit) (T.cutTree.avoid r) := by
  have edge : T.cutTree.edge v q := CutTree.edge_symm (child_edge T (hp ▸ T.parent_mem v hv hnv) hv ⟨hnv,hp⟩)
  have base := portal_metric T.cutTree.compatible edge.2.2 hr
  have vi : ∀ x, ¬Branch T.safeCuts v q x → RootedTree.color T x=0 :=
    fun x hx=>(RootedTree.color_valid T x).2 (discarded_valid T hv hnv hp hx)
  refine ⟨?_,?_,?_,base.accessSource,base.accessTarget⟩
  · intro i j hi hj
    have h := base.lipschitz i j hi hj
    unfold Guard P2775Blocked.penalized
    exact Nat.le_trans h (Nat.le_add_right _ _)
  · intro i j y hi hj hy
    have h := base.outsideSource i j y hi hj hy
    unfold Guard P2775Blocked.penalized
    rw [vi i hi,vi j hj]
    change dist T.safeCuts j y ≤ dist T.safeCuts i y+P2775Discrepancy.gap (dist T.safeCuts v i) (dist T.safeCuts v j) at h
    change dist T.safeCuts j y + _ ≤ dist T.safeCuts i y+_+_
    omega
  · intro i j x hi hj hx
    have h := base.outsideTarget i j x hi hj hx
    unfold Guard P2775Blocked.penalized
    rw [vi i hi,vi j hj]
    change dist T.safeCuts x i ≤ dist T.safeCuts x j+P2775Discrepancy.gap (dist T.safeCuts v i) (dist T.safeCuts v j) at h
    change dist T.safeCuts x i + _ ≤ dist T.safeCuts x j+_+_
    omega

-- The critical budget is one remaining preparation surcharge, not
-- two. If exact restoration would cost two, preserve the actual
-- suffix trace using the equal-depth discrepancy theorem with the
-- guarded metric. This produces a cheaper/equally cheap genuine plan
-- with fewer robot moves.
theorem critical_exclusion_of_window (T : RootedTree) {s v q z o m rest h t}
    (W : Window T.cutTree s v q s q z m rest ⟨s,h⟩ t o)
    (opt : Opt T ⟨s,h⟩ o ([v,q]++m++[v,q]++rest))
    (goal : t.robot=T.root) (valid : ValidHoles T.cutTree h)
    (es : T.cutTree.edge v s) (eq : T.cutTree.edge v q) (ez : T.cutTree.edge v z)
    (hnv : v≠T.root) (hp : T.par v=q)
    (hsq : s≠q) (hsz : s≠z) (hzq : z≠q)
    (outside : ∀ x∈q::rest, Branch T.safeCuts v q x)
    (budget : 2≤m.length) : False := by
  let limit := o+([v,q]++m++[v,q]++rest).length
  let d := Guard T limit
  let P := Branch T.safeCuts v s
  let Z := Branch T.safeCuts v z
  let Q := Branch T.safeCuts v q
  have hs : T.valid s := es.2.1
  have hq : T.valid q := eq.2.1
  have hz : T.valid z := ez.2.1
  have hmid := primitive_valid_final W.firstPlan hs W.entryValid
  have gpre := primitive_as_guarded (RootedTree.color T) (RootedTree.color_valid T) limit W.prefixPlan hs
  have gfirst := primitive_as_guarded (RootedTree.color T) (RootedTree.color_valid T) limit W.firstPlan hs
  have gsecond := primitive_as_guarded (RootedTree.color T) (RootedTree.color_valid T) limit W.secondPlan hmid.1
  have gpost := primitive_as_guarded (RootedTree.color T) (RootedTree.color_valid T) limit W.suffixPlan hq
  have ge := fork_geometry T.cutTree.compatible es.2.2 ez.2.2 eq.2.2
    (dist_pos hs hz hsz) (dist_pos hs hq hsq) (dist_pos hz hq hzq)
    (branch_self es.2.2) (branch_self eq.2.2)
  have hPZ := branch_disjoint T.cutTree.compatible es.2.2 ez.2.2 (dist_pos hs hz hsz)
  have hPQ := branch_disjoint T.cutTree.compatible es.2.2 eq.2.2 (dist_pos hs hq hsq)
  have hZQ := branch_disjoint T.cutTree.compatible ez.2.2 eq.2.2 (dist_pos hz hq hzq)
  have hAP : ¬P q := fun h=>hPQ q h (branch_self eq.2.2)
  have hBQ : ¬Q s := fun h=>hPQ s (branch_self es.2.2) h
  have haZ : ¬Z q := fun h=>hZQ q h (branch_self eq.2.2)
  have hbZ : ¬Z s := hPZ s (branch_self es.2.2)
  have hB2 : d s z=2 := by
    unfold d
    rw [guard_same hs hz]
    have hh := branch_distance T.cutTree.compatible es.2.2 (branch_self es.2.2)
      (fun h=>hPZ z h (branch_self ez.2.2))
    rw [es.2.2,ez.2.2] at hh
    exact hh
  rcases holes_list T W.a W.entryValid with ⟨E,hE,heSet⟩
  have enter : Walk T.cutTree.edge s [v] v := .cons (CutTree.edge_symm es) (.nil _)
  have leave : Walk T.cutTree.edge v [q] q := .cons eq (.nil _)
  have entry : ∀ x∈s::[v], W.a x=true := by
    intro x hx; simp at hx; rcases hx with rfl|rfl
    · exact W.entrance.1
    · exact W.entrance.2.1
  have exit : ∀ x∈v::[q], W.b x=true := by
    intro x hx; simp at hx; rcases hx with rfl|rfl
    · exact W.exit.2.1
    · exact W.exit.2.2
  have enterP : ∀ x∈s::[v], P x ∨ x=v := by
    intro x hx; simp at hx; rcases hx with rfl|rfl
    · exact .inl (branch_self es.2.2)
    · exact .inr rfl
  have leaveQ : ∀ x∈v::[q], ¬P x ∧ ¬Z x := by
    intro x hx; simp at hx; rcases hx with rfl|rfl
    · exact ⟨center_not_branch _ _ _,center_not_branch _ _ _⟩
    · exact ⟨hAP,haZ⟩
  have hbOut : ∀ x∈v::[q], x≠s := by
    intro x hx; simp at hx; rcases hx with rfl|rfl
    · exact CutTree.edge_ne es
    · exact Ne.symm hsq
  have hEntry : ∀ x, (Z x∨x=q) → x≠s ∧ z≠s ∧ T.cutTree.avoid s x z :=
    fork_entry_access T.cutTree.compatible es.2.2 ez.2.2 (dist_pos hs hz hsz) (branch_self es.2.2) hAP
  have hExit : ∀ x, (Z x∨x=s) → x≠q ∧ z≠q ∧ T.cutTree.avoid q z x :=
    fork_exit_access T.cutTree.compatible eq.2.2 ez.2.2 (dist_pos hq hz (Ne.symm hzq)) (branch_self eq.2.2) hBQ
  have rep := replace_actual_critical_trace (d:=d) (guard_diag T limit) (guard_triangle T limit)
    (guard_symm T limit) P Z s v z q q s W.a W.b W.mid W.firstCost W.secondCost _ _
    gfirst.counted gsecond.counted E hE heSet ge W.entrance.2.2 W.exit.1 W.witness
    haZ hbZ (guarded_neighbor_bound eq ez) hB2
    (fun x hx=>guard_near ez eq hx) (fun x hx=>guard_near ez es hx)
    [v] [q] enter leave entry exit enterP leaveQ (center_not_branch _ _ _) hAP
    (CutTree.edge_ne eq) hbOut ez (CutTree.edge_symm ez) hEntry hExit
  have en : (if W.a z then 0 else 2)≤2 := by cases hx:W.a z <;> simp [hx]
  have hsum := W.sumCost
  have optG := optimal_primitive_is_guarded (rooted_connected T) (RootedTree.color T)
    (RootedTree.color_valid T) valid opt
  rcases rep with ⟨c,rep,hcost⟩|⟨c,rep,hcost,h1,h2⟩
  · have alt : Trace d T.cutTree.avoid T.cutTree.edge (W.preCost+c+W.postCost) ([v,z,v,q]++rest) ⟨s,h⟩ t := by
      simpa using (gpre.append rep).append gpost
    have hh := optG t _ _ goal alt
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  · have metrics : ∀ r, ¬(¬Q r) → P2775Discrepancy.RegionMetric (fun x=>¬Q x) (dist T.safeCuts v) d (T.cutTree.avoid r) := by
      intro r hr
      classical
      exact guard_portal T es.1 hnv hp (Classical.not_not.mp hr)
    have hzQ : ¬Q z := hZQ z (branch_self ez.2.2)
    have hd : dist T.safeCuts v s=dist T.safeCuts v z := es.2.2.trans ez.2.2.symm
    have houtside : ∀ x∈q::rest, ¬(¬Q x) := fun x hx hn=>hn (outside x hx)
    rcases equal_depth_trace metrics (fun _ _ _ h=>endpoint_avoid h)
      gpost houtside hBQ hzQ hsz h1 h2 hd with ⟨t',c',hsuf,hpaid,hgoal⟩
    have alt : Trace d T.cutTree.avoid T.cutTree.edge (W.preCost+c+c') ([v,z,v,q]++rest) ⟨s,h⟩ t' := by
      simpa using (gpre.append rep).append hsuf
    have hh := optG t' _ _ (hgoal.trans goal) alt
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega

#print axioms critical_exclusion_of_window
end P2775Concrete
