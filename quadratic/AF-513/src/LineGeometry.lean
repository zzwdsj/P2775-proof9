import LineMatch
import LayerSources
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

def horizontal (T : RootedTree) (s : Nat) :=
  lineDist (level T s) (T.dep s)

theorem horizontal_real (vs : T.valid s) (a : 0<level T s x) (b : 0<level T s z) :
    horizontal T s x z=net (level T s x) (level T s z) :=
  line_real a (level_cap vs _) b (level_cap vs _)
#print axioms horizontal_real

theorem axis_gap (vs : T.valid s) (h : level T s x < level T s z) :
    T.cutTree.distance x z = radial T s x + radial T s z + net (level T s x) (level T s z) := by
  let i := level T s x
  have sp := ascent_spine vs
  have cap := level_cap vs z
  have hi : i+1≤T.dep s := Nat.le_trans h cap
  have proj (y : Nat) : i+1≤level T s y ↔
      Branch T.cutTree.cuts (ascent T s i) (ascent T s (i+1)) y :=
    projection_branch sp (j:=i+1) (by omega) hi y
  have e := branch_distance T.cutTree.compatible (spine_edge sp hi).2.2
    ((proj z).mp h) (mt (proj x).mpr (Nat.not_succ_le_self _))
  have a := spine_offset vs (j:=i) (v:=z) (Nat.le_of_lt h)
  have b := spine_offset vs (v:=z) (j:=level T s z) (Nat.le_refl _)
  unfold radial net CutTree.distance at *
  rw [dist_symm _ x z,e]
  dsimp [i] at *
  omega
#print axioms axis_gap

theorem pair_upper (vs : T.valid s) (a : 0<level T s x) (b : 0<level T s z) :
    T.cutTree.distance x z ≤ radial T s x + radial T s z + horizontal T s x z := by
  rw [horizontal_real vs a b]
  rcases Nat.lt_trichotomy (level T s x) (level T s z) with lt|eq|gt
  · exact Nat.le_of_eq (axis_gap vs lt)
  · have tri := dist_triangle T.cutTree.cuts x (ascent T s (level T s x)) z
    rw [dist_symm _ x (ascent T s _)] at tri
    unfold radial CutTree.distance
    rw [← eq]
    omega
  · rw [show T.cutTree.distance x z=T.cutTree.distance z x from dist_symm _ _ _,axis_gap vs gt]
    unfold net
    omega
#print axioms pair_upper

theorem task_tip (vs : T.valid s) (g : Good T s Q) (tgt : Tasks T s Q z) :
    radial T s z≤1 := by
  rcases List.mem_append.mp tgt with h|h
  · obtain ⟨k,_,hi,rfl⟩ := mainRange_mem.mp h
    rw [(center_level vs (i:=k) (by omega)).2]
    decide
  · obtain ⟨⟨k,v⟩,m,rfl⟩ := List.mem_map.mp h
    have p : Parking T.cutTree (ascent T s) (T.dep s) k v := (g.1 _ m).2
    have l : level T s v=k := parking_projection (ascent_spine vs) p
    change radial T s v ≤ 1
    unfold radial
    rw [l]
    exact Nat.le_of_eq p.edge.2.2
#print axioms task_tip

def rebate (T : RootedTree) (s x z : Nat) :=
  if level T s x=level T s z ∧ 0<radial T s x ∧ 0<radial T s z then 2 else 0

theorem pair_lower (vs : T.valid s) (a : 0<level T s x) (b : 0<level T s z)
    (tip : radial T s z≤1) :
    radial T s x + radial T s z + horizontal T s x z ≤
      T.cutTree.distance x z + rebate T s x z := by
  rw [horizontal_real vs a b]
  rcases Nat.lt_trichotomy (level T s x) (level T s z) with lt|eq|gt
  · rw [axis_gap vs lt]; omega
  · have h := dist_triangle T.cutTree.cuts (ascent T s (level T s x)) z x
    have k := dist_triangle T.cutTree.cuts (ascent T s (level T s x)) x z
    rw [dist_symm _ z x] at h
    unfold net rebate radial CutTree.distance at *
    rw [← eq]
    rw [← eq] at tip
    split <;> omega
  · rw [show T.cutTree.distance x z=T.cutTree.distance z x from dist_symm _ _ _,axis_gap vs gt]
    unfold net
    omega
#print axioms pair_lower

theorem park_direct (vs : T.valid s) (va : ValidHoles T.cutTree A)
    (lo : 0<i) (hi : i<T.dep s) (m : x∈sideHoles T s A i) :
    ∃ z, Parking T.cutTree (ascent T s) (T.dep s) i z ∧ level T s z=level T s x ∧
      radial T s z=1 ∧ T.cutTree.distance x z+2=radial T s x+radial T s z := by
  obtain ⟨_,l,off⟩ := (side_index va s i).mem x |>.mp m
  obtain ⟨z,p,ins⟩ := side_at_level vs lo hi l off
  have j : level T s z=i := parking_projection (ascent_spine vs) p
  have eq : radial T s z=1 := by unfold radial; rw [j]; exact p.edge.2.2
  refine ⟨z,p,j.trans l.symm,eq,?_⟩
  rw [eq]
  unfold radial
  rw [l]
  unfold Inside Branch at ins
  unfold CutTree.distance
  rw [dist_symm _ x z]
  omega
#print axioms park_direct

end Scan
end P2775Temporal
