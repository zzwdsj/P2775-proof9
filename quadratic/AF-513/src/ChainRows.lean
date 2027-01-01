import OrderRows
namespace Rows
open Bridge Round2

-- A column slice is already debt-sorted by AF.cpp 669-673. Reuse its park,
-- l, f and m fields. The default ask is unreachable at all actual indices.
def assemble (base : Batch) (rs : List Row) : Batch :=
  { base with n := rs.length, ask := fun i => (rs[i]?.map req).getD (base.ask i) }

structure Columns (base : Batch) : Prop where
  fixed : ∀ j, j < base.m → (base.f j).a + (base.f j).l = base.park.k
  costs : ∀ j, j < base.m → Word (base.f j).c
  sorted : ∀ j, j+1 < base.m → (base.f j).b ≤ (base.f (j+1)).b

variable {base : Batch} {rs : List Row} {b : Block}
theorem ask_eq (base : Batch) {i : Nat} (hi : i < rs.length) :
    (assemble base rs).ask i = req rs[i] := by
  simp [assemble,List.getElem?_eq_getElem hi]

theorem chain_rows (c : Columns base) (a : Family rs) : Chain (assemble base rs) := by
  intro i j hi hj
  change i+1 < rs.length at hi
  have h0 : i < rs.length := by omega
  have h := List.pairwise_iff_getElem.mp a.order i (i+1) h0 hi (by omega)
  have x := a.good _ (List.getElem_mem h0)
  have y := a.good _ (List.getElem_mem hi)
  unfold raw
  rw [ask_eq _ hi,ask_eq _ h0]
  exact adjacent x y h _ _ (c.sorted j hj)

theorem arrays (c : Columns base) (a : Family rs) : Arrays (assemble base rs) := by
  refine ⟨c.fixed,c.costs,fun _ _ => chain_rows c a,?_⟩
  intro i hi
  change i < rs.length at hi
  rw [ask_eq _ hi]
  have h := a.good _ (List.getElem_mem hi)
  obtain ⟨g,w⟩ := represents h
  obtain ⟨gc,gw⟩ := kernel g h.old
  obtain ⟨wc,ww⟩ := kernel w h.new
  exact ⟨h.pos,(quota h).1,(quota h).2,gc,wc,gw,ww,fun _ => frontier h⟩

def batches (b : Block) (lo hi : Int) : List (List Row) :=
  [terminal b hi] ++ ((List.range' 1 32).map (fun (u : Nat) => low b lo hi u)) ++
    ((List.range' 1 6).map (colour b lo hi))

theorem families (a : Local b) (lo hi : Int) :
    (batches b lo hi).length = 39 ∧ ∀ rs ∈ batches b lo hi, Family rs := by
  refine ⟨by simp [batches],?_⟩
  intro rs mem
  simp only [batches,List.mem_append,List.mem_singleton,List.mem_map] at mem
  rcases mem with (rfl|⟨u,hu,rfl⟩)|⟨c,_,rfl⟩
  · exact terminal_ok a hi
  · obtain ⟨j,_,e⟩ := List.mem_range'.mp hu
    exact low_ok a _ _ _ (by omega)
  · exact colour_ok a lo hi c

def calls (b : Block) (base : Batch) :=
  batches b (base.f 0).b (base.f (base.m-1)).b

theorem segment_arrays (a : Local b) (c : Columns base) (mem : rs ∈ calls b base) :
    Arrays (assemble base rs) ∧ Chain (assemble base rs) := by
  have h := (families a _ _).2 rs mem
  exact ⟨arrays c h,chain_rows c h⟩

theorem segment_batchRows (a : Local b) (c : Columns base) (mem : rs ∈ calls b base) :
    let x := assemble base rs
    (selected x).probes ≤ 37*x.n + 25*x.m ∧
    (∀ i, (forRow x i).length ≤ 16) ∧
    (∀ i d, i < x.n → d < 4 → Feasible x i →
      ∃ j, (i,j) ∈ (selected x).calls ∧ j < x.m ∧ RealBand x i d j ∧
        valid (x.ask i) (x.f j) (back (x.ask i) (x.f j)) ∧
        ∀ k, k < x.m → RealBand x i d k → (x.f k).a ≤ (x.f j).a) := by
  obtain ⟨_,p,_,bound,cover,_⟩ := batchRows_ok (segment_arrays a c mem).1
  exact ⟨p,bound,cover⟩

#print axioms ask_eq
#print axioms chain_rows
#print axioms arrays
#print axioms families
#print axioms segment_arrays
#print axioms segment_batchRows
end Rows
