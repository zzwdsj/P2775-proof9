import CostFinalCertificate
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

-- Before Job exists: occupied start, start=target, all_of succeeds.
-- No suffix table, set, DP allocation or budget pass is charged here.
def inputSlots (G : Adj T) := (T.vertices.map fun u => (G.g u).length).sum
def initialTicks (G : Adj T) (A : Holes) (s p : Nat) :=
  if A s then pathTicks G.g T.root (T.vertices.length+T.vertices.length) s p [] else []
def initialFee (G : Adj T) (A : Holes) (s p : Nat) :=
  let l := initialTicks G A s p
  let v := lineVec l
  3*inputSlots G + 6*T.vertices.length + 8 +
    l.length + 2*v.moved + v.size +
    if A s then (((List.range (T.dep s+1)).map (ascent T s)).takeWhile A).length+1 else 0

theorem initial_prefix (G : Adj T) (A : Holes) (s p : Nat) (vs : T.valid s)
    (l r : List Tick) (e : initialTicks G A s p=l++r) :
    let n := T.vertices.length
    l.length≤n*(n+3) ∧ (starts l).length≤n ∧
    (lineVec l).cap≤2*n ∧ (lineVec l).moved≤2*n ∧ active l≤n := by
  intro n
  let k := T.vertices.length+T.vertices.length
  have q := tour_tree G k s p vs
  have d := distinct_length q.1 q.2.1
  have b := map_cap (tour G.g k s p) (fun u => (G.g u).length+3) (n+3) (by
    intro u m
    have v : T.valid u := q.2.1 m
    exact Nat.add_le_add_right (distinct_length (G.nd u v)
      (fun x a => ((G.edges u v x).mp a).2.1)) _)
  have lim := Nat.le_trans b (Nat.mul_le_mul_right _ d)
  have z := line_fold l ⟨0,0,0⟩ (Nat.le_refl _)
  dsimp only [lineVec,active] at z ⊢
  have inc : Included G.g (initialTicks G A s p) (tour G.g k s p) := by
    unfold initialTicks
    split
    · exact path_included _ _ _ _ _ _
    simp [Included,starts]
  obtain ⟨h,c⟩ := inc
  have a := h.length_le
  rw [e,starts,List.filterMap_append,List.length_append] at a
  rw [e,List.length_append,walkBill] at c
  unfold starts at z ⊢
  unfold n at *
  omega
#print axioms initial_prefix

theorem initial_bounds (G : Adj T) (A : Holes) (s p : Nat) (vs : T.valid s) :
    let n := T.vertices.length
    initialFee G A s p≤40*(n*n) ∧
    ∀ a b c, initialTicks G A s p=a++b++c →
      inputSlots G+2*n+(lineVec a).cap+(lineVec (a++b)).cap+
        10*(active (a++b)+1)+64≤peakCells n := by
  intro n
  have pos : 0<n := List.length_pos_of_mem T.root_mem
  have sq := sq_pos pos
  have v : inputSlots G≤n*n := map_cap _ _ _ fun u m =>
    distinct_length (G.nd u m) fun x a => ((G.edges u m x).mp a).2.1
  let l := initialTicks G A s p
  have h := initial_prefix G A s p vs l [] (List.append_nil _).symm
  have a := line_fold l ⟨0,0,0⟩ (Nat.le_refl _)
  have k := (List.takeWhile_sublist (l:=(List.range (T.dep s+1)).map (ascent T s)) A).length_le
  rw [List.length_map,List.length_range] at k
  have := depth_size vs
  constructor
  · dsimp only [initialFee,lineVec,l] at h a ⊢
    rw [Nat.mul_add] at h
    unfold n at *
    split <;> omega
  intro x y z e
  have := initial_prefix G A s p vs (x++y) z e
  rw [List.append_assoc] at e
  have := initial_prefix G A s p vs x (y++z) e
  unfold peakCells
  unfold n at *
  omega
#print axioms initial_bounds
end P2775Temporal.Scan.Phys
