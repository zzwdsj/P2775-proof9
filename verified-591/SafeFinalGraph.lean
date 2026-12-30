import SafeFinalAccess
import RootInput
import RearVolume
namespace P2775Temporal.Scan.Phys

theorem graph_access (I : InputTree) (hi : I.n < 1000) (u : Nat) (hu : u < I.n) (bit : Bool) :
    Index u I.n ∧ Index bit.toNat 2 ∧ (I.g u).length ≤ I.n ∧
    (I.route u).length < I.n ∧
    (∀ v ∈ I.g u, Index v I.n) ∧
    (∀ v ∈ u::I.route u, Index v I.n) ∧
    ((I.g u).length = 2 → Index 0 (I.g u).length ∧ Index 1 (I.g u).length) := by
  have len := distinct_length (w:=List.range I.n) (I.nd u hu)
    (fun v m => List.mem_range.mpr (I.edge u hu v m).1)
  rw [List.length_range] at len
  have e (x : Nat) (h : x < I.n) : Index x I.n := by unfold Index; omega
  refine ⟨e u hu,by unfold Index; cases bit <;> decide,len,I.route_size hu,
    fun v m => e v (I.edge u hu v m).1,?_,by unfold Index; omega⟩
  suffices ∀ x l t, P2775Trace.Walk (fun a b => b∈I.g a) x l t →
      x < I.n → ∀ v ∈ x::l, Index v I.n from this _ _ _ (I.simple hu).1 hu
  intro x l t walk
  induction walk with
  | nil => intro h v m; rw [List.mem_singleton.mp m]; exact e _ h
  | cons step _ ih =>
    intro h v m
    rcases List.mem_cons.mp m with rfl|a
    · exact e _ h
    · exact ih (I.edge _ h _ step).1 v a
#print axioms graph_access

end P2775Temporal.Scan.Phys

