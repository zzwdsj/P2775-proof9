import UsedGroups
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

theorem Axis.strict (d : Axis T y s h) : h<T.dep y := by
  have := d.dep
  have := T.depth_step s d.vs d.ne
  omega

theorem Axis.zero (d : Axis T y u 1) :
    limb T u y x=true ↔ level T y x=0 := by
  have ny : y≠T.root := by
    intro m
    have := d.bound
    rw [m,T.root_depth] at this
    omega
  have par : T.par y=u := d.top
  have e : T.cutTree.edge y u := by rw [← d.top]; exact spine_edge (ascent_spine d.vy) (i:=0) d.bound
  rw [limb_true,show level T y x=0 ↔ ¬0<level T y x by omega,front_level d.vy ny,par]
  exact (opposite_branch (CutTree.edge_symm e).2.2 x).symm

theorem Axis.sibling (d : Axis T y u 1) :
    siblings T u y x=true ↔ level T y x=1 ∧ x≠u := by
  simp only [siblings,peer0,minusRegion,back,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,beq_iff_eq,d.zero,limb_true (s:=u) (a:=T.par u),
    ← front_level d.vs d.ne,d.proj]
  omega

theorem Axis.side (d : Axis T y u 1) (m : siblings T u y x=true) : SideAt T y 1 x := by
  obtain ⟨l,ne⟩ := d.sibling.mp m
  exact side_at_level d.vy (by decide) d.strict l (by rwa [d.top])

theorem Axis.y_distance (d : Axis T y u 1) (m : limb T u y x=true)
    (pos : 0<level T y v) :
    T.cutTree.distance x v=T.cutTree.distance u x+T.cutTree.distance u v := by
  have e : T.cutTree.edge y u := by rw [← d.top]; exact spine_edge (ascent_spine d.vy) (i:=0) d.bound
  have out : ¬Inside T u y v := fun i => Nat.ne_of_gt pos (d.zero.mp (limb_true.mpr i))
  exact branch_distance T.cutTree.compatible (CutTree.edge_symm e).2.2 (limb_true.mp m) out

theorem SideAt.away (vy : T.valid y) (pk : Good T y P) (side : SideAt T y i x)
    (task : Tasks T y P v) (away : (i,v)∉P) :
    T.cutTree.distance x v =
      T.cutTree.distance (ascent T y i) x + T.cutTree.distance (ascent T y i) v := by
  obtain ⟨z,p,ins⟩ := side
  apply branch_distance T.cutTree.compatible p.edge.2.2 ins
  intro bad
  have sp := ascent_spine vy
  have eq : level T y v=i := parking_branch_projection sp p bad
  rcases List.mem_append.mp task with main|stop
  · obtain ⟨j,_,hi,rfl⟩ := mainRange_mem.mp main
    have e : level T y (ascent T y j)=j := spine_project sp (by omega)
    rw [← eq,e] at bad
    exact center_not_branch _ _ _ bad
  · obtain ⟨⟨j,t⟩,mem,rfl⟩ := List.mem_map.mp stop
    have e : level T y t=j := parking_projection sp (pk.1 _ mem).2
    exact away (by rw [← eq,e]; exact mem)

theorem points_len (T : RootedTree) (A : Holes) (C : Region) :
    (points T A C).length=volume T A C := by rw [volume,List.countP_eq_length_filter]; rfl

theorem points_bound {C : Region} {xs : List Nat} (nd : xs.Nodup) (sub : xs ⊆ points T A C) :
    xs.length≤volume T A C := by
  have l := (split_subset nd (List.filter_sublist.nodup T.nd) sub).length_eq
  rw [List.length_append] at l
  rw [← points_len]
  exact Nat.le.intro l.symm

theorem after_match {f : Bool} {xs : List Nat} (src : M.map Prod.fst=xs.map (Prod.mk f))
    (e : Wire) (me : e∈M) : e.1.1=f ∧ e.1.2∈xs := by
  have a : e.1∈xs.map (Prod.mk f) := by rw [← src]; exact List.mem_map.mpr ⟨_,me,rfl⟩
  obtain ⟨x,m,eq⟩ := List.mem_map.mp a
  rw [← eq]
  exact ⟨rfl,m⟩

#print axioms Axis.zero
#print axioms Axis.sibling
#print axioms Axis.side
#print axioms Axis.y_distance
#print axioms SideAt.away
#print axioms points_bound
#print axioms after_match

end P2775Temporal
