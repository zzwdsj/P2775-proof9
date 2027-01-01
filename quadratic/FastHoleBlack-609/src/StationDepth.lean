import LegacyStationRows
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {q : Option Nat} {c : List Nat}

theorem StationModes.initial_row (m : StationModes T y h P A q R c)
    (sp : RearSpan T y s h A) (ns : s≠T.root) (pk : Good T y P) (va : ValidHoles T.cutTree A)
    (flag : Bool) :
    (false,x)∈rowStock T y h P A (core T y h q++R) flag ↔
      (false,x)∉R.map Prod.fst ∧ A x=true ∧
      (SideAt T y 1 x ∨ (1<h ∧ SideAt T y h x)) ∧ flag=true := by
  have ax := sp.axis ns
  rw [(row_ok ax pk va _ flag).2,StockTest,List.map_append]
  constructor
  · rintro ⟨no,⟨hi,free⟩,ready⟩
    change level T y x≤h at hi
    change A x=true ∧ 0<level T y x at free
    refine ⟨fun p => no (List.mem_append_right _ p),free.1,?_,ready.mp (.inl rfl)⟩
    have ne : x≠ascent T y (level T y x) := by
      intro eq
      have mm := core_member free.2 hi T y q
      rw [← eq] at mm
      apply no
      cases q with
      | none => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,mm,rfl⟩)
      | some z =>
        by_cases c1 : x=ascent T y 2
        · obtain ⟨_,t,_,mt⟩ := m.support _ rfl
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_,mt,by simp [c1]⟩)
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,mm,by simp [supplyHome,c1,Own]⟩)
    have side := side_at_level sp.start free.2 (Nat.lt_of_le_of_lt hi ax.strict) rfl ne
    by_cases one : level T y x=1
    · exact .inl (one ▸ side)
    have top : level T y x=h := by
      obtain ⟨z,p,_⟩ := side
      exact Nat.le_antisymm hi (Nat.le_of_not_lt (sp.narrow _ _ p (by omega)))
    exact .inr ⟨by omega,top ▸ side⟩
  · rintro ⟨unused,free,side,rfl⟩
    obtain ⟨i,lo,hi,z,p,ins⟩ : ∃ i, 0<i ∧ i≤h ∧ SideAt T y i x := by
      rcases side with g|⟨lt,t⟩
      · exact ⟨1,by decide,sp.positive,g⟩
      · exact ⟨h,sp.positive,Nat.le_refl _,t⟩
    have proj : level T y x=i := parking_branch_projection (ascent_spine sp.start) p ins
    refine ⟨?_,⟨show level T y x≤h by omega,free,show 0<level T y x by omega⟩,
      iff_of_true (.inl rfl) rfl⟩
    intro bad
    obtain ⟨e,me,eq⟩ := List.mem_map.mp ((List.mem_append.mp bad).resolve_right unused)
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp me
    have ev : v=x := by
      cases q with
      | none => exact congrArg Prod.snd eq
      | some a =>
        simp only [supplyHome] at eq
        split at eq
        · simp at eq
        · exact congrArg Prod.snd eq
    obtain ⟨j,_,hj,hv⟩ := mainRange_mem.mp mv
    have ej : level T y (ascent T y j)=j := spine_project (ascent_spine sp.start) (by have := sp.limit; omega)
    rw [← ev,hv,ej] at proj
    rw [← ev,hv,proj] at ins
    exact center_not_branch _ _ _ ins

theorem Axis.center_depth (ax : Axis T y s h) (hi : i≤h) :
    T.cutTree.distance s (ascent T y i)=h-i := by
  rw [← ax.top,CutTree.distance,dist_symm]
  exact (ascent_spine ax.vy).geodesic _ _ hi ax.bound

theorem Axis.side_depth (ax : Axis T y s h) (hi : i≤h) (side : SideAt T y i x) :
    T.cutTree.distance s x=T.cutTree.distance (ascent T y i) x+(h-i) := by
  obtain ⟨z,p,inside⟩ := side
  have out : ¬Inside T (ascent T y i) z s := by
    intro ins
    have eq : level T y s=i := parking_branch_projection (ascent_spine ax.vy) p ins
    have top : level T y s=h := by rw [← ax.top]; exact spine_project (ascent_spine ax.vy) ax.bound
    rw [← eq,top,ax.top] at ins
    exact center_not_branch _ _ _ ins
  have a := branch_distance T.cutTree.compatible p.edge.2.2 inside out
  rw [dist_symm _ x s,dist_symm _ (ascent T y i) s] at a
  rw [← ax.center_depth hi]
  exact a

theorem Axis.park_depth (ax : Axis T y s h) (hi : i≤h)
    (p : Parking T.cutTree (ascent T y) (T.dep y) i x) :
    T.cutTree.distance s x=1+(h-i) := by
  rw [ax.side_depth hi ⟨x,p,branch_self p.edge.2.2⟩]
  exact congrArg (· + (h-i)) p.edge.2.2

theorem Axis.turn_depth (ax : Axis T y s h) (pos : 0<h) (zero : level T y x=0) :
    T.cutTree.distance s x=T.cutTree.distance (ascent T y 1) x+(h-1) := by
  have ny : ascent T y 1≠T.root := by
    have lt := ax.strict
    have dep := (ascent_level ax.vy (i:=1) (by omega)).2
    intro e; rw [e,T.root_depth] at dep; omega
  have d : Axis T y (ascent T y 1) 1 := ⟨ax.vy,Nat.le_trans pos ax.bound,rfl,ny⟩
  have top : level T y s=h := by rw [← ax.top]; exact spine_project (ascent_spine ax.vy) ax.bound
  have a := d.y_distance (v:=s) (d.zero.mpr zero) (by omega)
  unfold CutTree.distance at a
  rw [dist_symm _ x s,dist_symm _ (ascent T y 1) s] at a
  rw [← ax.center_depth pos]
  exact a

#print axioms StationModes.initial_row
#print axioms Axis.center_depth
#print axioms Axis.side_depth
#print axioms Axis.park_depth
#print axioms Axis.turn_depth

end P2775Temporal
