import GroupGeometry
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {m g : Nat} {xs : List Nat}

def yChoice (T : RootedTree) (A : Holes) (u y m : Nat) :=
  y :: (groupChoice T A (interior T u y) y (m-1)).holes

theorem ChosenGroups.y_list (ch : ChosenGroups T A H u y m g) (ax : Axis T y u 1) :
    (yChoice T A u y m).Nodup ∧ (yChoice T A u y m).length=m ∧
    yChoice T A u y m ⊆ points T H (limb T u y) := by
  have hy : limb T u y y=true := limb_true.mpr (branch_self (child_edge T ax.vs ax.vy
    (show Child T.par T.root u y from ⟨by
      intro e; have := ax.bound; rw [e,T.root_depth] at this; omega,ax.top⟩)).2.2)
  have e := interior_volume ax.vy hy H
  rw [ch.countY,ch.tip] at e
  have len := ch.inner.length_eq
  rw [points_len] at len
  refine ⟨List.nodup_cons.mpr ⟨?_,ch.inner.nodup_iff.mp (List.filter_sublist.nodup T.nd)⟩,?_,?_⟩
  · intro my
    have bad := ch.inner.mem_iff.mpr my
    simp [points,interior,minusRegion] at bad
  · simp only [yChoice,List.length_cons,← len]
    exact e.symm
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact List.mem_filter.mpr ⟨ax.vy,(Bool.and_eq_true _ _).mpr ⟨ch.tip,hy⟩⟩
    have a := ch.inner.mem_iff.mpr hz
    simp only [points,List.mem_filter,Bool.and_eq_true,interior,minusRegion] at a ⊢
    exact ⟨a.1,a.2.1,a.2.2.1⟩

theorem Delta.turn_prefix (del : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) (ax : Axis T y u 1) (tip : B y=true)
    (ch : ChosenGroups T A H u y (volume T B (limb T u y)) g)
    (nd : xs.Nodup) (sub : xs ⊆ points T B (limb T u y)) :
    let m := volume T B (limb T u y)
    let zs := (yChoice T A u y m).take xs.length
    zs.Nodup ∧ zs.length=xs.length ∧ zs ⊆ points T H (limb T u y) ∧
    (groupChoice T A (interior T u y) y (m-1)).fee + weight (T.cutTree.distance u) zs ≤
      cost (groupToll T (interior T u y) y) p + weight (T.cutTree.distance u) xs := by
  obtain ⟨nw,lw,sw⟩ := ch.y_list ax
  have cap := points_bound nd sub
  have len : ((yChoice T A u y (volume T B (limb T u y))).take xs.length).length=xs.length :=
    by rw [List.length_take,lw,Nat.min_eq_left cap]
  have sel := List.Subset.trans (List.take_subset xs.length _) sw
  refine ⟨(List.take_sublist _ _).nodup nw,len,sel,?_⟩
  obtain ⟨I,ni,si,li,le⟩ := choose_interior nd sub
  have j := del.nearest_joint va vb _ y ni si
  have hy := (ax.zero (x:=y)).mpr (show level T y y=0 from spine_project (ascent_spine ax.vy)
    (i:=0) (Nat.zero_le _))
  have m : volume T B (limb T u y)-1=volume T B (interior T u y) := by
    rw [interior_volume ax.vy hy,tip]; simp
  dsimp only at j ⊢
  rw [y_depth (fun z hz => ((Bool.and_eq_true _ _).mp (List.mem_filter.mp (sel hz)).2).2),len]
  rw [li] at j
  have w : weight (T.cutTree.distance y)
      ((yChoice T A u y (volume T B (limb T u y))).take xs.length) =
      weight (T.cutTree.distance y) ((groupChoice T A (interior T u y) y
        (volume T B (limb T u y)-1)).holes.take (xs.length-1)) := by
    cases xs <;> simp [yChoice,weight,CutTree.distance,dist_diag]
  rw [w,m]
  omega

#print axioms ChosenGroups.y_list
#print axioms Delta.turn_prefix

end P2775Temporal
