import AdjustedShape
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

variable {path : Nat → Nat} {r z : Nat} {R : Region}

theorem Parking.release_distance (sp : Spine T.cutTree path n)
    (park : Parking T.cutTree path n r z) {v}
    (later : r < project T.cutTree.cuts (path 0) (path n) v) :
    T.cutTree.distance z v = 1 + T.cutTree.distance (path r) v := by
  have out : ¬Inside T (path r) z v := fun i =>
    Nat.ne_of_lt later (parking_branch_projection sp park i).symm
  have eq := branch_distance T.cutTree.compatible park.edge.2.2 (branch_self park.edge.2.2) out
  rw [park.edge.2.2] at eq
  exact eq

theorem replace_parking {L M : List ParkEntry} {b j}
    (parks : ValidParks T.cutTree path n b (L++(r,z)::M))
    (park : Parking T.cutTree path n r j) :
    ValidParks T.cutTree path n b (L++(r,j)::M) ∧
    layers (L++(r,j)::M)=layers (L++(r,z)::M) := by
  have eq : layers (L++(r,j)::M)=layers (L++(r,z)::M) := by simp [layers]
  refine ⟨⟨?_,?_⟩,eq⟩
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact parks.1 _ (List.mem_append.mpr (.inl h))
    rcases List.mem_cons.mp h with h|h
    · subst e
      exact ⟨(parks.1 (r,z) (by simp)).1,park⟩
    · exact parks.1 _ (List.mem_append.mpr (.inr (.tail _ h)))
  · have old := parks.2
    simpa only [List.pairwise_append,List.pairwise_cons,List.mem_cons,Prod.fst,
      forall_eq_or_imp] using old

def ParkingGroup (T : RootedTree) (path : Nat → Nat) (n r : Nat) (R : Region) :=
  ∀ i, T.valid i → R i=true → ∃ j, Parking T.cutTree path n r j ∧ Inside T (path r) j i

theorem peer_parking {v : Nat} (vv : T.valid v) (park : Parking T.cutTree (ascent T v) (T.dep v) r z)
    (atCenter : ascent T v r=u) (left : ascent T v (r-1)=y)
    (members : ∀ i, T.valid i → R i=true → peers T u y i) :
    ParkingGroup T (ascent T v) (T.dep v) r R := by
  intro i vi hi
  obtain ⟨j,vj,c,ne,ins⟩ := members i vi hi
  have vu : T.valid u := atCenter ▸ park.edge.1
  have nu : u≠T.root := by
    have h := (ascent_level vv (Nat.le_of_lt park.interior)).2
    have hlt := park.interior
    rw [atCenter] at h
    intro e
    rw [e,T.root_depth] at h
    omega
  refine ⟨j,⟨park.positive,park.interior,?_,?_,?_⟩,?_⟩
  · rw [atCenter]; exact child_edge T vu vj c
  · rwa [left]
  · rw [ascent,atCenter]; exact child_not_parent T vu vj nu c
  · rwa [atCenter]

-- One selected source pays for this park. The other selected sources retain
-- their unit depth coefficient. The new park has the same outgoing release costs.
theorem Delta.nearest_park {xs : List Nat} (h : Delta A B p)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (sp : Spine T.cutTree path n) (park : Parking T.cutTree path n r z)
    (group : ParkingGroup T path n r R)
    (nu : (x::xs).Nodup) (sub : x::xs ⊆ points T B R) :
    let f := T.cutTree.distance (path r)
    let best := groupChoice T A R (path r) (volume T B R)
    ∃ i j rest, best.holes.take (x::xs).length = i::rest ∧
      (i::rest).Nodup ∧ rest.length=xs.length ∧
      Parking T.cutTree path n r j ∧ Inside T (path r) j i ∧
      T.cutTree.distance i j + 1 = f i ∧
      best.fee + T.cutTree.distance i j + weight f rest ≤
        cost (groupToll T R (path r)) p + T.cutTree.distance x z + weight f xs ∧
      ∀ v, r < project T.cutTree.cuts (path 0) (path n) v →
        T.cutTree.distance j v = T.cutTree.distance z v := by
  let f := T.cutTree.distance (path r)
  let best := groupChoice T A R (path r) (volume T B R)
  have len : (x::xs).length ≤ volume T B R := by
    have bound := (split_subset nu (List.filter_sublist.nodup T.nd) sub).length_eq
    rw [List.length_append] at bound
    change (x::xs).length ≤ T.vertices.countP (fun i => B i && R i)
    rw [List.countP_eq_length_filter]
    omega
  obtain ⟨nd,size,good,_⟩ := choice_shape T A R (path r) (volume_cap T B R)
  have take : (best.holes.take (x::xs).length).length = (x::xs).length := by
    rw [List.length_take,Nat.min_eq_left (size.symm ▸ len)]
  obtain ⟨i,rest,eq⟩ := List.exists_cons_of_ne_nil (l:=best.holes.take (x::xs).length)
    (by intro e; rw [e] at take; simp at take)
  have iIn : i∈best.holes := List.take_subset (x::xs).length _ (by rw [eq]; simp)
  obtain ⟨vi,gi⟩ := List.mem_filter.mp (good iIn)
  obtain ⟨j,new,ins⟩ := group i vi gi
  have direct : T.cutTree.distance i j + 1 = f i := by
    change dist T.cutTree.cuts i j + 1 = _
    rw [dist_symm _ i j]
    exact ins.symm
  refine ⟨i,j,rest,eq,?_,?_,new,ins,direct,?_,?_⟩
  · rw [← eq]; exact (List.take_sublist _ _).nodup nd
  · rw [eq] at take; simpa using take
  · have joint := h.nearest_joint va vb R (path r) nu sub
    change best.fee + weight f (best.holes.take (x::xs).length) ≤
      cost (groupToll T R (path r)) p + weight f (x::xs) at joint
    have old : f x ≤ T.cutTree.distance x z + 1 := by
      have tri := dist_triangle T.cutTree.cuts (path r) z x
      rw [park.edge.2.2,dist_symm _ z x,Nat.add_comm] at tri
      exact tri
    have cons : ∀ a l, weight f (a::l) = f a + weight f l := fun _ _ => rfl
    rw [eq,cons,cons] at joint
    change best.fee + T.cutTree.distance i j + weight f rest ≤
      cost (groupToll T R (path r)) p + T.cutTree.distance x z + weight f xs
    omega
  · intro v later
    rw [new.release_distance sp later,park.release_distance sp later]

#print axioms replace_parking
#print axioms peer_parking
#print axioms Delta.nearest_park

end P2775Temporal
