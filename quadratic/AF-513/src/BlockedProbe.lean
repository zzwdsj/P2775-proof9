import ProbeExtraction
namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global P2775Grammar

-- Invalid indices in the cut metric are exactly copies of the root.
theorem invalid_distance_to_root (T : RootedTree) {x y}
    (hx : ¬T.valid x) :
    dist T.safeCuts x y=dist T.safeCuts T.root y := by
  have hside : ∀ u, T.safeSide u x=T.safeSide u T.root := by
    intro u
    rw [safeSide_valid T.root_mem]
    have hfalse : T.vertices.contains x=false := by simpa [RootedTree.valid,List.contains_iff_mem] using hx
    simp [RootedTree.safeSide,show x∉T.vertices from hx]
  have aux : ∀ L : List Nat, dist (L.map T.safeSide) x y=dist (L.map T.safeSide) T.root y := by
    intro L
    induction L with
    | nil => rfl
    | cons u L ih => simp [dist,sep,hside u,ih]
  exact aux _

-- A finite ordinary tree has one branch through a neighbour of v
-- for every other actual vertex. Phantom indices are root copies,
-- so the same holds for all Nat when v is not the root.
theorem branch_neighbour_exists (T : RootedTree) {v x}
    (hv : T.valid v) (hnv : v≠T.root) (hne : x≠v) :
    ∃ z, T.cutTree.edge v z ∧ Branch T.safeCuts v z x := by
  by_cases hx : T.valid x
  · rcases rooted_connected T v x hv hx with ⟨l,hw,hnd⟩
    cases hw with
    | nil => contradiction
    | @cons v z l x edge tail =>
      exact ⟨z,edge,walk_stays_branch edge tail (branch_self edge.2.2) (List.nodup_cons.mp hnd).1⟩
  · rcases rooted_connected T v T.root hv T.root_mem with ⟨l,hw,hnd⟩
    cases hw with
    | nil => exact False.elim (hnv rfl)
    | @cons v z l y edge tail =>
      have h := walk_stays_branch edge tail (branch_self edge.2.2) (List.nodup_cons.mp hnd).1
      refine ⟨z,edge,?_⟩
      unfold Branch at h ⊢
      have h1 : dist T.safeCuts v x=dist T.safeCuts v T.root := by
        calc
          _=dist T.safeCuts x v := dist_symm _ _ _
          _=dist T.safeCuts T.root v := invalid_distance_to_root T hx
          _=_ := dist_symm _ _ _
      have h2 : dist T.safeCuts z x=dist T.safeCuts z T.root := by
        calc
          _=dist T.safeCuts x z := dist_symm _ _ _
          _=dist T.safeCuts T.root z := invalid_distance_to_root T hx
          _=_ := dist_symm _ _ _
      rw [h1,h2]; exact h

noncomputable def portColor (T : RootedTree) (v s : Nat)
    (hv : T.valid v) (hnv : v≠T.root) (x : Nat) : Nat :=
  if he : x=v then s else Classical.choose (branch_neighbour_exists T hv hnv he)

theorem port_self {T : RootedTree} {v s hv hnv} : portColor T v s hv hnv v=s := by
  simp [portColor]

theorem port_is_branch {T : RootedTree} {v s hv hnv x} (hne : x≠v) :
    T.cutTree.edge v (portColor T v s hv hnv x) ∧ Branch T.safeCuts v (portColor T v s hv hnv x) x := by
  unfold portColor
  rw [dif_neg hne]
  exact Classical.choose_spec (branch_neighbour_exists T hv hnv hne)

theorem port_neighbour {T : RootedTree} {v s hv hnv x}
    (edge : T.cutTree.edge v x) :
    portColor T v s hv hnv x=x := by
  have hp := port_is_branch (T:=T) (v:=v) (s:=s) (hv:=hv) (hnv:=hnv) (Ne.symm (CutTree.edge_ne edge))
  by_cases he : portColor T v s hv hnv x=x
  · exact he
  · exact False.elim (branch_disjoint T.cutTree.compatible hp.1.2.2 edge.2.2
      (dist_pos hp.1.2.1 edge.2.1 he) x hp.2 (branch_self edge.2.2))

theorem same_port_avoid {T : RootedTree} {v s hv hnv x y}
    (hx : x≠v) (hy : y≠v) (eq : portColor T v s hv hnv x=portColor T v s hv hnv y) :
    T.cutTree.avoid v x y := by
  have h1 := (port_is_branch (T:=T) (v:=v) (s:=s) (hv:=hv) (hnv:=hnv) hx).2
  have h2 := (port_is_branch (T:=T) (v:=v) (s:=s) (hv:=hv) (hnv:=hnv) hy).2
  rw [←eq] at h2
  have htri := dist_triangle T.safeCuts x (portColor T v s hv hnv x) y
  rw [dist_symm T.safeCuts x (portColor T v s hv hnv x)] at htri
  unfold Branch at h1 h2
  change dist T.safeCuts x y<dist T.safeCuts x v+dist T.safeCuts v y
  rw [dist_symm T.safeCuts x v]
  omega

def SideBan (T : RootedTree) (v s q x : Nat) : Prop :=
  T.cutTree.edge v x ∧ x≠s ∧ x≠q

theorem crossing_blocked_or_robot {T : RootedTree} {v s q hv hnv}
    {x y : Nat} (edge : T.cutTree.edge x y)
    (hne : portColor T v s hv hnv x≠portColor T v s hv hnv y) :
    SideBan T v s q x ∨ SideBan T v s q y ∨ x=q ∨ y=q := by
  by_cases hx : x=v
  · subst x
    have he := port_neighbour (s:=s) (hv:=hv) (hnv:=hnv) edge
    rw [port_self,he] at hne
    by_cases hy : y=q
    · exact .inr (.inr (.inr hy))
    · exact .inr (.inl ⟨edge,Ne.symm hne,hy⟩)
  · by_cases hy : y=v
    · subst y
      have he := port_neighbour (s:=s) (hv:=hv) (hnv:=hnv) (CutTree.edge_symm edge)
      rw [port_self,he] at hne
      by_cases hq : x=q
      · exact .inr (.inr (.inl hq))
      · exact .inl ⟨CutTree.edge_symm edge,hne,hq⟩
    · have h1 := port_is_branch (T:=T) (v:=v) (s:=s) (hv:=hv) (hnv:=hnv) hx
      have h2 := port_is_branch (T:=T) (v:=v) (s:=s) (hv:=hv) (hnv:=hnv) hy
      have hd := dist_pos h1.1.2.1 h2.1.2.1 hne
      have hnot := branch_disjoint T.cutTree.compatible h2.1.2.2 h1.1.2.2
        (by rw [dist_symm]; exact hd) y h2.2
      have eq := branch_distance T.cutTree.compatible h1.1.2.2 h1.2 hnot
      have hdist := edge.2.2
      have b1 := h1.2
      have b2 := h2.2
      unfold Branch at b1 b2
      change dist T.safeCuts x y=dist T.safeCuts v x+dist T.safeCuts v y at eq
      change dist T.safeCuts x y=1 at hdist
      omega

-- No chosen side hole at any real intermediate board of the normalized q
-- stop: therefore no original elementary move crosses a region color.
-- The blocked-detour theorem yields a genuine improving macro plan.
theorem exclude_blocked_roundtrip (T : RootedTree) {s v q o rest h t}
    (R : RoundTrip T.cutTree s v q rest ⟨s,h⟩ t o)
    (opt : Opt T ⟨s,h⟩ o ([v,q,v,s]++rest)) (goal : t.robot=T.root)
    (hv : T.valid v) (hnv : v≠T.root)
    (es : T.cutTree.edge v s) (eq : T.cutTree.edge v q)
    (valid : ValidHoles T.cutTree h)
    (blocked : P2775Blocked.StationarySlides T.cutTree.distance T.cutTree.edge q (SideBan T v s q) R.stationaryCost R.a R.b) :
    False := by
  let color := portColor T v s hv hnv
  rcases holes_list T R.a R.entryValid with ⟨A,nd,aset⟩
  let limit := o+([v,q,v,s]++rest).length
  let d := Guard T limit
  have aux : ∀ {n a b}, P2775Blocked.StationarySlides T.cutTree.distance T.cutTree.edge q (SideBan T v s q) n a b →
      P2775Blocked.StationarySlides d T.cutTree.edge q (SideBan T v s q) n a b := by
    intro n a b h
    induction h with
    | nil hb => exact .nil hb
    | @slide a b x y n hedge hne hx hy h1 h2 hb hb' tail ih =>
      have he := guard_same (limit:=limit) hedge.1 hedge.2.1
      change P2775Blocked.StationarySlides d T.cutTree.edge q (SideBan T v s q) (T.cutTree.distance x y+n) a b
      rw [←he]
      exact .slide hedge hne hx hy h1 h2 hb hb' ih
  have guardSlides := aux blocked
  rcases P2775Blocked.blocked_primitive_detour_replace
    (d:=d) (avoid:=T.cutTree.avoid) (adj:=T.cutTree.edge)
    (guard_diag T limit) (guard_triangle T limit) color s v q (SideBan T v s q)
    R.a R.b R.stationaryCost guardSlides
    (fun x y hedge hx hy=>CutTree.edge_avoid hedge eq.2.1 hx hy)
    (fun x y hedge hne=>crossing_blocked_or_robot hedge hne)
    R.entry.1 R.entry.2.1 R.exit.1 R.exit.2.1 (CutTree.edge_symm es) es A nd aset
    (fun x y hx hy hEq=>same_port_avoid hx hy hEq) with ⟨c',rep',hcost'⟩
  have gpre := primitive_as_guarded (RootedTree.color T) (RootedTree.color_valid T) limit R.prefixPlan es.2.1
  have gpost := primitive_as_guarded (RootedTree.color T) (RootedTree.color_valid T) limit R.suffixPlan es.2.1
  have alt : Trace d T.cutTree.avoid T.cutTree.edge (R.preCost+c'+R.postCost) ([v,s]++rest) ⟨s,h⟩ t := by
    simpa using (gpre.append rep').append gpost
  have optG := optimal_primitive_is_guarded (rooted_connected T) (RootedTree.color T) (RootedTree.color_valid T) valid opt
  have hh := optG t _ _ goal alt
  have hsum := R.sumCost
  simp only [List.length_append,List.length_cons,List.length_nil] at hh
  omega

#print axioms exclude_blocked_roundtrip
end P2775Concrete
