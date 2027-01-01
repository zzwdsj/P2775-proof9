import DeferredRoute
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual
variable {T : RootedTree}
variable {u a z : Nat} {P : List ParkEntry} {E H : Holes} {b : PairList Nat} {G : List Event}

def Outside (T : RootedTree) (u z x : Nat) :=
  ¬Branch T.cutTree.cuts u z x

theorem forward_outside (vu : T.valid u) (ne : u≠T.root)
    (vz : T.valid z) (cz : Child T.par T.root u z) {x} (hx : 0<level T u x) :
    Outside T u z x := by
  have sp := ascent_spine vu
  have du := T.depth_step _ vu ne
  have edge := child_edge T vu vz cz
  have ep : T.cutTree.edge u (T.par u) := spine_edge sp (i:=0) (by omega)
  have dis := branch_disjoint T.cutTree.compatible edge.2.2 ep.2.2
    (sep_valid (T:=T.cutTree) vz ep.2.1 (child_not_parent T vu vz ne cz))
  exact fun h => dis x h ((projection_branch sp (j:=1) (by omega) (by omega) x).mp hx)


theorem park_exchange (vu : T.valid u) (vz : T.valid z) (cz : Child T.par T.root u z)
    (p : PairList Nat) (ns : (src p).Nodup) (nd : (dst p).Nodup)
    (valid : ValidHoles T.cutTree H) (ready : ∀ x∈src p, H x=true)
    (srcOut : ∀ x∈src p, Outside T u z x)
    (dstOut : ∀ x∈dst p, Outside T u z x)
    (vd : ∀ x∈dst p, T.valid x) :
    ∃ F k, Primitive T.cutTree k [] ⟨z,H⟩ ⟨z,F⟩ ∧ k≤cost T.cutTree.distance p ∧
      (∀ x∈dst p, F x=true) ∧ (∀ x, H x=true → x∉src p → F x=true) := by
  classical
  let color := fun x : Nat => if T.cutTree.valid x then 0 else 1
  have cv : ∀ x, color x=0 ↔ T.cutTree.valid x := by
    intro x; by_cases h : T.cutTree.valid x <;> simp [color,h]
  let lim := cost T.cutTree.distance p
  let d := P2775Blocked.penalized T.cutTree.distance color (lim+1)
  have edge := child_edge T vu vz cz
  have safe : ∀ x y, Outside T u z x → Outside T u z y →
      x≠z ∧ y≠z ∧ T.cutTree.avoid z x y := by
    intro x y hx hy
    have av := avoid_outside_branch T.cutTree.compatible edge.2.2
      (branch_self edge.2.2) hx hy
    exact ⟨(endpoint_avoid av).1,(endpoint_avoid av).2,av⟩
  obtain ⟨F,k,run,fee,done,keep⟩ := initial_supply (d:=d) (adj:=T.cutTree.edge)
    (P2775Blocked.penalized_diag _ (dist_diag T.cutTree.cuts) _ _)
    (P2775Blocked.penalized_triangle _ (dist_triangle T.cutTree.cuts) _ _)
    z _ H p ns nd ready srcOut dstOut safe
  have eq : cost d p=lim := valid_pair_cost color cv lim p
    (fun x h => valid x (ready x h)) vd
  rw [eq] at fee
  exact ⟨F,k,guarded_macro_real (rooted_connected T) color cv lim run valid fee,fee,done,keep⟩


theorem prepare_child (vu : T.valid u) (ne : u≠T.root)
    (va : T.valid a) (ca : Child T.par T.root u a)
    (vz : T.valid z) (cz : Child T.par T.root u z)
    (ea : E a=true) (eu : E u=true) (ep : E (T.par u)=true) :
    ∃ H k, Primitive T.cutTree k [] ⟨T.par u,E⟩ ⟨T.par u,H⟩ ∧ k≤2 ∧
      H (T.par u)=true ∧ H u=true ∧ H z=true ∧
      ∀ x, x≠a → E x=true → H x=true := by
  cases ez : E z with
  | true => exact ⟨E,0,.nil _,by omega,ep,eu,ez,fun _ _ h => h⟩
  | false =>
    have az : a≠z := by intro eq; rw [eq,ez] at ea; contradiction
    have ua := child_edge T vu va ca
    have uz := child_edge T vu vz cz
    have au := (CutTree.edge_ne ua).symm
    have ap := child_not_parent T vu va ne ca
    have zp := child_not_parent T vu vz ne cz
    have up : u≠T.par u := CutTree.edge_ne (T:=T.cutTree)
      (rooted_edge_to_cut T ⟨vu,T.parent_mem _ vu ne,.inl ⟨ne,rfl⟩⟩)
    have walk : Walk T.cutTree.edge a [u,z] z :=
      .cons (CutTree.edge_symm ua) (.cons uz (.nil _))
    have run := endpoint_exchange_real walk (by simp [au,az,CutTree.edge_ne uz])
      (T.par u) (by simp [Ne.symm ap,Ne.symm up,Ne.symm zp]) E ea ez
    refine ⟨_,_,run,by simp,?_,?_,?_,?_⟩
    · simp [shift,Ne.symm ap,ep]
    · simp [shift,Ne.symm au,eu]
    · simp [shift,Ne.symm az]
    · intro x xa hx; simp [shift,xa,hx]


def ShortStop (T : RootedTree) (u z : Nat) (m : List Nat) :=
  m=[z,u] ∨ ∃ y, T.valid y ∧ Child T.par T.root u y ∧ y≠z ∧ m=[y,u,z,u]

structure Prepared (T : RootedTree) (u a : Nat) (E : Holes) (b : PairList Nat) where
  z : Nat
  child : Child T.par T.root u z
  F : Holes
  m : List Nat
  k : Nat
  short : ShortStop T u z m
  run : Primitive T.cutTree k (u::m) ⟨T.par u,E⟩ ⟨u,F⟩
  fee : k+m.length ≤ cost T.cutTree.distance (early u a b)+4
  freeU : F u=true
  freeZ : F z=true
  done : ∀ v∈dst (early u a b), F v=true

theorem early_facts (S : SplitRoute T u P E a b G) :
    (src (early u a b)).Nodup ∧ (dst (early u a b)).Nodup ∧
    (∀ x∈src (early u a b), E x=true ∧ x≠u ∧ x≠a) ∧
    ∀ x∈dst (early u a b), Tasks T u P x := by
  have nd : (dst b).Nodup := (List.pairwise_append.mp S.unique).1
  refine ⟨S.distinct.sublist (List.filter_sublist.map _),
    nd.sublist (List.filter_sublist.map _),?_,?_⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    simp [early,hold] at he
    exact ⟨S.ready _ (List.mem_map.mpr ⟨e,he.1,rfl⟩),he.2⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact (S.rule e (List.mem_filter.mp he).1).1


theorem single_park (S : SplitRoute T u P E a b G)
    (vu : T.valid u) (ne : u≠T.root) (ve : ValidHoles T.cutTree E)
    (ca : Child T.par T.root u a) (vz : T.valid z) (cz : Child T.par T.root u z)
    (vp : ValidParks T.cutTree (ascent T u) (T.dep u) 0 P)
    (ea : E a=true) (eu : E u=true) (ep : E (T.par u)=true)
    (outside : ∀ x∈src (early u a b), Outside T u z x) :
    Nonempty (Prepared T u a E b) := by
  obtain ⟨ns,nd,ready,task⟩ := early_facts S
  obtain ⟨H,i,pre,le,hp,hu,hz,keep⟩ := prepare_child vu ne (ve a ea) ca vz cz ea eu ep
  have vq := T.parent_mem _ vu ne
  have vh := (primitive_valid_final pre vq ve).2
  obtain ⟨F,j,park,fee,done,saved⟩ := park_exchange vu vz cz _ ns nd vh
    (fun x h => keep x (ready x h).2.2 (ready x h).1) outside
    (fun x h => forward_outside vu ne vz cz (task_vertex_positive (ascent_spine vu) vp (task x h)))
    (fun x h => task_vertex_valid (ascent_spine vu) vp (task x h))
  have uz := child_edge T vu vz cz
  have pu := child_edge T vq vu (show Child T.par T.root (T.par u) u from ⟨ne,rfl⟩)
  have fu := saved u hu (fun h => (ready u h).2.1 rfl)
  have fz := saved z hz (fun h => outside z h (branch_self uz.2.2))
  have back : Primitive T.cutTree 0 [u] ⟨z,F⟩ ⟨u,F⟩ :=
    .robot (CutTree.edge_symm uz) fz fu (.nil _)
  have trip : Primitive T.cutTree j [u,z,u] ⟨T.par u,H⟩ ⟨u,F⟩ :=
    .robot pu hp hu (.robot uz hu hz (by simpa using park.append back))
  exact ⟨⟨z,cz,F,[z,u],i+j,.inl rfl,pre.append trip,by simp; omega,fu,fz,done⟩⟩

#print axioms park_exchange
#print axioms prepare_child
#print axioms single_park
end P2775Temporal
