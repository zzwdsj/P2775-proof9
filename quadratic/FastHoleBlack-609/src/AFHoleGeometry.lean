import AFHoleCap

namespace AFHoleGeometry
open AFHoleCap P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s i x : Nat} {A : Holes}

def sites (T : RootedTree) (s : Nat) (A : Holes) (i : Nat) :=
  (if A (ascent T s i) then [ascent T s i] else []) ++ sideHoles T s A i

theorem sites_mem (vs : T.valid s) (va : ValidHoles T.cutTree A) (hi : i≤T.dep s) :
    x∈sites T s A i ↔ A x=true ∧ level T s x=i := by
  have hl := (center_level vs hi).1
  have hs := (side_index va s i).mem x
  unfold sites
  by_cases hx : x=ascent T s i
  · subst x
    by_cases hc : A (ascent T s i)=true <;> simp [hc,hs,hl]
  · by_cases hc : A (ascent T s i)=true <;> simp [hc,hx,hs]

theorem sites_nd (va : ValidHoles T.cutTree A) (s i : Nat) :
    (sites T s A i).Nodup := by
  have h := (side_index va s i).unique
  unfold sites
  by_cases hc : A (ascent T s i)=true
  · simp only [hc,if_true,List.singleton_append]
    apply List.nodup_cons.mpr
    refine ⟨?_,h⟩
    intro m
    exact ((side_index va s i).mem _ |>.mp m).2.2 rfl
  · simpa [hc] using h

theorem site_supply (T : RootedTree) (s : Nat) (A : Holes) (i : Nat) :
    supply (row T s A i)=((sites T s A i).length : Int) := by
  unfold supply row sites
  by_cases h : A (ascent T s i)=true <;> simp [h] <;> omega

def front (T : RootedTree) (s : Nat) (A : Holes) :=
  (List.range' 1 (T.dep s)).flatMap (sites T s A)

theorem front_mem (vs : T.valid s) (va : ValidHoles T.cutTree A) :
    x∈front T s A ↔ A x=true ∧ 0<level T s x := by
  unfold front
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨lo,up⟩ := List.mem_range'_1.mp hi
    obtain ⟨hA,hL⟩ := (sites_mem vs va (by omega)).mp hx
    exact ⟨hA,by omega⟩
  · rintro ⟨hA,hL⟩
    have hi := level_cap vs x
    refine ⟨level T s x,List.mem_range'_1.mpr ⟨by omega,by omega⟩,?_⟩
    exact (sites_mem vs va hi).mpr ⟨hA,rfl⟩

theorem front_nd (vs : T.valid s) (va : ValidHoles T.cutTree A) :
    (front T s A).Nodup := by
  unfold front
  change List.Pairwise (fun a b=>a≠b) _
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    exact sites_nd va s i
  · have hnd : (List.range' 1 (T.dep s)).Nodup := List.nodup_range'
    have pair : List.Pairwise (fun a b=>a≠b) (List.range' 1 (T.dep s)) := hnd
    -- For any distinct rows, membership levels differ. We use the range's
    -- all-elements upper bound to invoke sites_mem on both.
    apply List.Pairwise.imp_of_mem (R:=fun a b=>a≠b) (S:=fun a b=>∀ x∈sites T s A a,∀ y∈sites T s A b,x≠y) _ pair
    intro a b ha hb hn x hx y hy e
    subst y
    obtain ⟨_,hA⟩ := List.mem_range'_1.mp ha
    obtain ⟨_,hB⟩ := List.mem_range'_1.mp hb
    have h1 := (sites_mem vs va (by omega)).mp hx
    have h2 := (sites_mem vs va (by omega)).mp hy
    exact hn (h1.2.symm.trans h2.2)

theorem budget_front (T : RootedTree) (s : Nat) (A : Holes) :
    budget (rows T s A)=((front T s A).length : Int) := by
  unfold rows front
  generalize List.range' 1 (T.dep s)=indices
  induction indices with
  | nil => rfl
  | cons i tl ih => simp [budget,List.flatMap_cons,site_supply,ih]

theorem rear_nd (T : RootedTree) (s : Nat) (A : Holes) :
    (rearPoints T s A).Nodup := by
  unfold rearPoints points
  exact List.filter_sublist.nodup T.nd

theorem partition (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) :
    (rearPoints T s A++front T s A).Perm (T.vertices.filter A) := by
  apply same_points
  · rw [nodup_append_iff]
    refine ⟨rear_nd T s A,front_nd vs va,?_⟩
    intro x hx y hy e
    subst y
    have h1 := (rear_points vs ns va).mp hx
    have h2 := (front_mem vs va).mp hy
    omega
  · exact List.filter_sublist.nodup T.nd
  · intro x
    rw [List.mem_append,rear_points vs ns va,front_mem vs va,List.mem_filter]
    constructor
    · rintro (h|h) <;> exact ⟨va x h.1,h.1⟩
    · rintro ⟨_,h⟩
      by_cases e : level T s x=0
      · exact .inl ⟨h,e⟩
      · exact .inr ⟨h,by omega⟩

theorem rear_positive (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A)
    (ha : A s=true) : 1≤(rearPoints T s A).length := by
  have h := (center_level vs (i:=0) (by omega)).1
  have p : s∈rearPoints T s A := (rear_points vs ns va).mpr ⟨ha,by simpa using h⟩
  exact List.length_pos_of_mem p

def H (T : RootedTree) (A : Holes) := (T.vertices.filter A).length-1
def rearH (T : RootedTree) (s : Nat) (A : Holes) := (rearPoints T s A).length-1

theorem real_holes_partition (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) :
    (rearH T s A : Int)+budget (rows T s A)=(H T A : Int) := by
  have p := (partition vs ns va).length_eq
  rw [List.length_append] at p
  have hrear := rear_positive vs ns va ha
  rw [budget_front]
  unfold rearH H
  omega

#print axioms sites_mem
#print axioms front_nd
#print axioms budget_front
#print axioms partition
#print axioms rear_positive
#print axioms real_holes_partition
end AFHoleGeometry

