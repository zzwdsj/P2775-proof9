import DonorPlan
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s v z x j a l c p : Nat} {A B : Holes} {Q : List ParkEntry}

def radial (T : RootedTree) (s v : Nat) :=
  T.cutTree.distance (ascent T s (level T s v)) v

theorem donor_distance (vs : T.valid s) (pv : 0<level T s v) :
    T.cutTree.distance v (T.par s)=level T s v-1+radial T s v := by
  have e : T.cutTree.distance s v=1+T.cutTree.distance (T.par s) v :=
    spine_offset vs (j:=1) pv
  have d := spine_offset vs (v:=v) (j:=level T s v) (by omega)
  rw [show T.cutTree.distance v (T.par s)=T.cutTree.distance (T.par s) v from dist_symm _ _ _]
  unfold radial
  omega
#print axioms donor_distance
theorem donor_center (vs : T.valid s) (hj : 0<j) (le : j≤level T s v) :
    level T s (ascent T s j)=j ∧
    T.cutTree.distance v (T.par s)=T.cutTree.distance v (ascent T s j) +
      T.cutTree.distance (ascent T s j) (T.par s) := by
  have sp := ascent_spine vs
  have bound : level T s v ≤ T.dep s := by
    have h := project_bound T.cutTree.cuts s (ascent T s (T.dep s)) v
    have e : dist T.cutTree.cuts s (ascent T s (T.dep s))=T.dep s :=
      by simpa using sp.geodesic 0 (T.dep s) (by omega) (by omega)
    rw [e] at h; exact h
  refine ⟨spine_project sp (by omega),?_⟩
  have e : T.cutTree.distance s v=1+T.cutTree.distance (T.par s) v :=
    spine_offset vs (j:=1) (by omega)
  have d := spine_offset vs le
  have b : T.cutTree.distance (T.par s) (ascent T s j)=j-1 :=
    sp.geodesic 1 j hj (by omega)
  unfold CutTree.distance at *
  rw [dist_symm _ v (T.par s),dist_symm _ v (ascent T s j),dist_symm _ (ascent T s j) (T.par s)]
  omega
#print axioms donor_center
def FirstReal (T : RootedTree) (s : Nat) (A : Holes) (v : Nat) :=
  ∀ j, 0<j → j≤level T s v → A (ascent T s j)=true → ascent T s j=v

theorem normalize_give (vs : T.valid s) (va : ValidHoles T.cutTree A)
    (hw : A (T.par s)=false) (hv : A v=true) (pv : 0<level T s v)
    (g : FrontCost T s Q (seeded A (T.par s) v) a l c p) :
    ∃ z q, A z=true ∧ 0<level T s z ∧ FirstReal T s A z ∧
      FrontCost T s Q (seeded A (T.par s) z) a l c q ∧
      T.cutTree.distance z (T.par s)+q ≤ T.cutTree.distance v (T.par s)+p := by
  generalize he : T.cutTree.distance v (T.par s)=d
  induction d using Nat.strongRecOn generalizing v p with
  | ind d ih =>
    by_cases h : FirstReal T s A v
    · exact ⟨v,p,hv,pv,h,g,by omega⟩
    unfold FirstReal at h
    obtain ⟨j,h⟩ := Classical.not_forall.mp h
    simp only [Classical.not_imp] at h
    obtain ⟨hj,le,hz,ne⟩ := h
    obtain ⟨lev,eq⟩ := donor_center vs hj le
    have lt : 0<T.cutTree.distance v (ascent T s j) :=
      sep_valid (T:=T.cutTree) (va _ hv) (va _ hz) (Ne.symm ne)
    obtain ⟨F,u,k,i,plan,rfl,rfl,rfl,rfl⟩ := g
    have fee := plan.exchange_fee (ascent T s j)
    obtain ⟨z,q,f,r,o,g',b⟩ := ih (T.cutTree.distance (ascent T s j) (T.par s))
      (by omega) hz (by omega)
      ⟨_,_,_,_,plan.change hv pv hz hw,rfl,rfl,List.length_map _,rfl⟩ rfl
    exact ⟨z,q,f,r,o,g',by omega⟩
#print axioms normalize_give
end P2775Temporal
