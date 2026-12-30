import FrontCapacity
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

-- Keep vertex identities through the sort. Only the final projection drops them.
def sideHoles (T : RootedTree) (s : Nat) (A : Holes) (i : Nat) :=
  nearest (radial T s) (T.vertices.filter fun x =>
    A x && decide (level T s x=i ∧ x≠ascent T s i))

def row (T : RootedTree) (s : Nat) (A : Holes) (i : Nat) : Layer :=
  ⟨i,A (ascent T s i),(sideHoles T s A i).map (radial T s),
    if i<T.dep s ∧ 0<branchCount T s i then 1 else 0,decide (i=T.dep s)⟩

def rows (T : RootedTree) (s : Nat) (A : Holes) :=
  (List.range' 1 (T.dep s)).map (row T s A)

theorem level_cap (vs : T.valid s) (x : Nat) : level T s x ≤ T.dep s := by
  have h := project_bound T.cutTree.cuts s (ascent T s (T.dep s)) x
  have e : dist T.cutTree.cuts s (ascent T s (T.dep s))=T.dep s :=
    by simpa using (ascent_spine vs).geodesic 0 (T.dep s) (by omega) (by omega)
  rw [e] at h
  exact h
#print axioms level_cap

theorem side_index (va : ValidHoles T.cutTree A) (s i : Nat) :
    Indexed (radial T s) (fun x => A x=true ∧ level T s x=i ∧ x≠ascent T s i)
      (sideHoles T s A i) := by
  refine ⟨(nearest_perm _ _).nodup_iff.mpr (List.filter_sublist.nodup T.nd),
    nearest_order _ _,fun x => ?_⟩
  rw [sideHoles,(nearest_perm _ _).mem_iff,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨va _ h.1,h⟩⟩
#print axioms side_index

theorem row_mem : r∈rows T s A ↔ ∃ i, 0<i ∧ i≤T.dep s ∧ row T s A i=r := by
  simp only [rows,List.mem_map,List.mem_range'_1]
  constructor
  · rintro ⟨k,⟨lo,hi⟩,e⟩
    exact ⟨k,by omega,by omega,e⟩
  · rintro ⟨k,lo,hi,e⟩
    exact ⟨k,⟨lo,by omega⟩,e⟩
#print axioms row_mem

theorem row_indices (T : RootedTree) (s : Nat) (A : Holes) :
    (rows T s A).map Layer.idx=List.range' 1 (T.dep s) := by
  simp [rows,Function.comp_def,row]
#print axioms row_indices

theorem row_stop (vs : T.valid s) (lo : 0<i) :
    (row T s A i).canStop=1 ↔ BranchAt T s i := by
  change (if i<T.dep s ∧ 0<branchCount T s i then 1 else 0) = 1 ↔ _
  rw [show ∀ b : Prop, ∀ [Decidable b], ((if b then 1 else 0 : Nat)=1) ↔ b from
    fun b _ => by split <;> simp_all]
  constructor
  · rintro ⟨hi,h⟩
    rw [branchCount,List.countP_pos_iff] at h
    obtain ⟨x,_,e⟩ := h
    obtain ⟨l,ne⟩ := of_decide_eq_true e
    obtain ⟨z,p,_⟩ := side_at_level vs lo hi l ne
    exact ⟨z,p⟩
  · rintro ⟨z,p⟩
    have b : SideAt T s i z := ⟨z,p,branch_self p.edge.2.2⟩
    refine ⟨p.interior,?_⟩
    rw [branchCount,List.countP_pos_iff]
    exact ⟨z,p.edge.2.1,decide_eq_true ⟨b.level_eq vs,b.off⟩⟩
#print axioms row_stop

theorem side_positive (vs : T.valid s) (va : ValidHoles T.cutTree A)
    (h : x∈sideHoles T s A i) : 0<radial T s x := by
  obtain ⟨f,l,off⟩ := (side_index va s i).mem x |>.mp h
  have hi := level_cap vs x
  unfold radial
  rw [l]
  exact sep_valid (T:=T.cutTree) ((ascent_spine vs).valid i (by omega)) (va _ f) (Ne.symm off)
#print axioms side_positive

theorem side_sorted (vs : T.valid s) (va : ValidHoles T.cutTree A) (i : Nat) :
    (row T s A i).side.Pairwise (· ≤ ·) ∧ ∀ h∈(row T s A i).side, 0<h := by
  refine ⟨List.pairwise_map.mpr (side_index va s i).order,?_⟩
  intro h mh
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mh
  exact side_positive vs va mx
#print axioms side_sorted

theorem side_min (va : ValidHoles T.cutTree A) {xs : List Nat}
    (nd : xs.Nodup) (sub : xs ⊆ sideHoles T s A i) :
    xs.length ≤ (row T s A i).side.length ∧
    ((row T s A i).side.take xs.length).sum ≤ weight (radial T s) xs := by
  have g := side_index va s i
  have eq := (split_subset nd g.unique sub).length_eq
  rw [List.length_append] at eq
  change _ ≤ (List.map _ _).length ∧ _
  rw [List.length_map]
  refine ⟨by omega,?_⟩
  simpa only [row,weight,List.map_take] using prefix_minimal g.order g.unique nd sub
#print axioms side_min

theorem side_draw (va : ValidHoles T.cutTree A)
    (cap : m+d ≤ (row T s A i).side.length) :
    ∃ use give : List Nat, use.length=m ∧ give.length=d ∧
      (use++give).Nodup ∧ (use++give) ⊆ sideHoles T s A i ∧
      weight (radial T s) use + weight (radial T s) give =
        ((row T s A i).side.take (m+d)).sum := by
  let xs := (sideHoles T s A i).take (m+d)
  have len : xs.length=m+d := by
    simp only [row,List.length_map] at cap
    simp only [xs,List.length_take,Nat.min_eq_left cap]
  refine ⟨xs.take m,xs.drop m,by rw [List.length_take,len]; omega,
    by rw [List.length_drop,len]; omega,?_⟩
  rw [← weight_append,List.take_append_drop]
  exact ⟨(List.take_sublist _ _).nodup (side_index va s i).unique,List.take_subset _ _,
    by simp only [xs,weight,row,List.map_take]⟩
#print axioms side_draw

end Scan
end P2775Temporal
