import WindowExtraction
namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global P2775Grammar P2775Matching P2775Local

def Guard (T : RootedTree) (limit : Nat) :=
  P2775Blocked.penalized T.cutTree.distance (RootedTree.color T) (limit+1)

theorem guard_same {T : RootedTree} {limit x y}
    (hx : T.valid x) (hy : T.valid y) : Guard T limit x y=T.cutTree.distance x y := by
  have hc := (RootedTree.color_valid T x).2 hx
  have hd := (RootedTree.color_valid T y).2 hy
  simp [Guard,P2775Blocked.penalized,hc,hd]

theorem guard_diag (T : RootedTree) (limit : Nat) (x : Nat) : Guard T limit x x=0 :=
  P2775Blocked.penalized_diag _ (dist_diag T.safeCuts) _ _ x

theorem guard_triangle (T : RootedTree) (limit : Nat) :
    ∀ x y z, Guard T limit x z≤Guard T limit x y+Guard T limit y z :=
  P2775Blocked.penalized_triangle _ (dist_triangle T.safeCuts) _ _

theorem guard_symm (T : RootedTree) (limit x y : Nat) :
    Guard T limit x y=Guard T limit y x := by
  simp [Guard,P2775Blocked.penalized,CutTree.distance,dist_symm,eq_comm]

theorem guard_near {T : RootedTree} {limit v z A x}
    (hz : T.cutTree.edge v z) (ha : T.cutTree.edge v A)
    (hx : ¬Branch T.safeCuts v z x) :
    Guard T limit x A≤Guard T limit x z := by
  have h := near_neighbour T.cutTree.compatible hz.2.2 ha.2.2 hx
  have h1 := (RootedTree.color_valid T A).2 ha.2.1
  have h2 := (RootedTree.color_valid T z).2 hz.2.1
  unfold Guard P2775Blocked.penalized
  rw [h1,h2]
  exact Nat.add_le_add_right h _

theorem guarded_neighbor_bound {T : RootedTree} {limit v A z}
    (ha : T.cutTree.edge v A) (hz : T.cutTree.edge v z) :
    Guard T limit A z≤2 := by
  rw [guard_same ha.2.1 hz.2.1]
  have h := dist_triangle T.safeCuts A v z
  have h1 := (CutTree.edge_symm ha).2.2
  have h2 := hz.2.2
  change dist T.safeCuts A z≤2
  change dist T.safeCuts A v=1 at h1
  change dist T.safeCuts v z=1 at h2
  omega

theorem dist_pos {T : RootedTree} {a b} (ha : T.valid a) (hb : T.valid b)
    (hne : a≠b) : 0<dist T.safeCuts a b := by
  by_cases h : dist T.safeCuts a b=0
  · exact False.elim (hne (rooted_separating T a b ha hb h))
  · omega

theorem holes_list (T : RootedTree) (a : Holes) (ha : ValidHoles T.cutTree a) :
    ∃ E : List Nat, E.Nodup ∧ holeSet E=a := by
  refine ⟨T.vertices.filter a,List.filter_sublist.nodup T.nd,?_⟩
  funext x
  change (T.vertices.filter a).contains x=a x
  cases h : a x with
  | false => simp [List.contains_iff_mem,h]
  | true =>
    have hx : x∈T.vertices := ha x h
    simp [List.contains_iff_mem,h,hx]

-- All geometric conditions for the ordinary case follow from six
-- neighbouring vertices around v. A and B may be z itself.
theorem regular_exclusion_of_window (T : RootedTree) {s v A B q z o m rest h t}
    (W : Window T.cutTree s v A B q z m rest ⟨s,h⟩ t o)
    (opt : Opt T ⟨s,h⟩ o ([v,A]++m++[v,q]++rest))
    (goal : t.robot=T.root) (valid : ValidHoles T.cutTree h) (free : h s=true)
    (es : T.cutTree.edge v s) (eA : T.cutTree.edge v A)
    (eB : T.cutTree.edge v B) (eq : T.cutTree.edge v q) (ez : T.cutTree.edge v z)
    (hsq : s≠q) (hsz : s≠z) (hzq : z≠q) (hsA : s≠A) (hBq : B≠q)
    (short : 0<m.length)
    (budget : (if A=z then 0 else 2)+(if B=z then 0 else 2)≤m.length) :
    False := by
  let limit := o+([v,A]++m++[v,q]++rest).length
  let d := Guard T limit
  let P := Branch T.safeCuts v s
  let Z := Branch T.safeCuts v z
  let Q := Branch T.safeCuts v q
  have hs : T.valid s := es.2.1
  have hq : T.valid q := eq.2.1
  have hz : T.valid z := ez.2.1
  have hA : T.valid A := eA.2.1
  have hB : T.valid B := eB.2.1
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
  have hAP : ¬P A := fun hp =>
    branch_disjoint T.cutTree.compatible es.2.2 eA.2.2 (dist_pos hs hA hsA) A hp (branch_self eA.2.2)
  have hBQ : ¬Q B := fun hQ =>
    branch_disjoint T.cutTree.compatible eB.2.2 eq.2.2 (dist_pos hB hq hBq) B (branch_self eB.2.2) hQ
  have haZ : W.a z=false → ¬Z A := by
    intro hf hz'
    by_cases he : A=z
    · have hh := (congrArg W.a he).symm.trans W.entrance.2.2
      rw [hh] at hf; contradiction
    · exact branch_disjoint T.cutTree.compatible eA.2.2 ez.2.2
        (dist_pos hA hz he) A (branch_self eA.2.2) hz'
  have hbZ : W.b z=false → ¬Z B := by
    intro hf hz'
    by_cases he : B=z
    · have hh := (congrArg W.b he).symm.trans W.exit.1
      rw [hh] at hf; contradiction
    · exact branch_disjoint T.cutTree.compatible eB.2.2 ez.2.2
        (dist_pos hB hz he) B (branch_self eB.2.2) hz'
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
    · exact ⟨fun hp=>hPQ _ hp (branch_self eq.2.2),
        fun hz=>hZQ _ hz (branch_self eq.2.2)⟩
  have hbOut : ∀ x∈v::[q], x≠B := by
    intro x hx; simp at hx; rcases hx with rfl|rfl
    · exact CutTree.edge_ne eB
    · exact Ne.symm hBq
  have hEntry : ∀ x, (Z x∨x=A) → x≠s ∧ z≠s ∧ T.cutTree.avoid s x z :=
    fork_entry_access T.cutTree.compatible es.2.2 ez.2.2 (dist_pos hs hz hsz) (branch_self es.2.2) hAP
  have hExit : ∀ x, (Z x∨x=B) → x≠q ∧ z≠q ∧ T.cutTree.avoid q z x :=
    fork_exit_access T.cutTree.compatible eq.2.2 ez.2.2 (dist_pos hq hz (Ne.symm hzq)) (branch_self eq.2.2) hBQ
  rcases replace_actual_trace (d:=d) (guard_diag T limit) (guard_triangle T limit)
    (guard_symm T limit) P Z s v z q A B W.a W.b W.mid W.firstCost W.secondCost _ _
    gfirst.counted gsecond.counted E hE heSet ge W.entrance.2.2 W.exit.1 W.witness
    haZ hbZ (guarded_neighbor_bound eA ez) (guarded_neighbor_bound eB ez)
    (fun x hx=>guard_near ez eA hx) (fun x hx=>guard_near ez eB hx)
    [v] [q] enter leave entry exit enterP leaveQ (center_not_branch _ _ _) hAP
    (CutTree.edge_ne eA) hbOut ez (CutTree.edge_symm ez) hEntry hExit with ⟨c,rep,hcost⟩
  have rep' : Trace d T.cutTree.avoid T.cutTree.edge c [v,z,v,q] ⟨s,W.a⟩ ⟨q,W.b⟩ := rep
  have alt : Trace d T.cutTree.avoid T.cutTree.edge (W.preCost+c+W.postCost) ([v,z,v,q]++rest) ⟨s,h⟩ t := by
    simpa using (gpre.append rep').append gpost
  have optG := optimal_primitive_is_guarded (rooted_connected T) (RootedTree.color T)
    (RootedTree.color_valid T) valid opt
  have hh := optG t _ _ goal alt
  have en : (if W.a z then 0 else 2)≤(if A=z then 0 else 2) := by
    by_cases he : A=z
    · have hh := (congrArg W.a he).symm.trans W.entrance.2.2
      simp only [he,hh,if_true]; omega
    · cases hv : W.a z <;> simp [he,hv]
  have ex : (if W.b z then 0 else 2)≤(if B=z then 0 else 2) := by
    by_cases he : B=z
    · have hh := (congrArg W.b he).symm.trans W.exit.1
      simp only [he,hh,if_true]; omega
    · cases hv : W.b z <;> simp [he,hv]
  have sum := W.sumCost
  simp only [List.length_append,List.length_cons,List.length_nil] at hh
  omega


theorem regular_window_exclusion (T : RootedTree) {s v A B q z o m rest h t}
    (old : Primitive T.cutTree o ([v,A]++m++[v,q]++rest) ⟨s,h⟩ t)
    (opt : Opt T ⟨s,h⟩ o ([v,A]++m++[v,q]++rest))
    (goal : t.robot=T.root) (valid : ValidHoles T.cutTree h) (free : h s=true)
    (es : T.cutTree.edge v s) (eA : T.cutTree.edge v A)
    (eB : T.cutTree.edge v B) (eq : T.cutTree.edge v q) (ez : T.cutTree.edge v z)
    (hsq : s≠q) (hsz : s≠z) (hzq : z≠q) (hsA : s≠A) (hBq : B≠q)
    (lastB : (A::m).getLast?=some B) (witness : z∈A::m)
    (short : 0<m.length)
    (budget : (if A=z then 0 else 2)+(if B=z then 0 else 2)≤m.length) :
    False := by
  rcases extract_window old es.2.1 valid free hsA hBq lastB witness with ⟨W⟩
  exact regular_exclusion_of_window T W opt goal valid free es eA eB eq ez hsq hsz hzq hsA hBq short budget

#print axioms regular_window_exclusion
end P2775Concrete
