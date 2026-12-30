import FinalIntegrationScopes
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def liveNodes (pre : List Event) (z : Seed) :=
  (pre.filterMap (selected false)).filter fun x => decide (invocation x=invocation z)

theorem fresh_cut (key : Seed → TraceFinal.Key) (ks : List TraceFinal.Key) (xs : List Action)
    (pre post : List Event) (z : Seed) (b : Bool)
    (cut : events key ks xs=pre++.emplace z b::post) :
    b=true ↔ key z∉ks ∧ key z∉(pre.filterMap (selected false)).map key := by
  induction xs generalizing pre ks with
  | nil => cases pre <;> contradiction
  | cons x xs ih =>
    cases x with
    | inl l =>
      cases pre with
      | nil => rw [events,List.nil_append] at cut; cases cut
      | cons e es =>
        rw [events,List.cons_append] at cut
        obtain ⟨rfl,t⟩ := List.cons.inj cut
        exact ih ks es t
    | inr y =>
      rw [events] at cut
      cases pre with
      | nil =>
        rw [List.nil_append] at cut
        cases List.cons.inj cut |>.1
        simp
      | cons e es =>
        rw [List.cons_append] at cut
        obtain ⟨rfl,t⟩ := List.cons.inj cut
        have r := ih _ _ t
        by_cases h : key y∈ks
        · simpa [h,selected] using r
        · simpa [h,selected,and_assoc,and_left_comm,and_comm] using r
#print axioms fresh_cut

theorem insertion_result (j : Job T W) {pre post : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a=pre++.emplace z b::post) :
    b=true ↔ ∀ y∈liveNodes pre z, j.adj.signature W.holes (tip y)≠j.adj.signature W.holes (tip z) := by
  rw [fresh_cut (j.adj.seenKey W.holes) [] _ _ _ _ _ cut]
  simp only [List.not_mem_nil,not_false_eq_true,true_and,List.mem_map,not_exists,not_and,
    liveNodes,List.mem_filter,decide_eq_true_eq,Adj.seenKey,Prod.mk.injEq]
  constructor
  · intro h y m
    exact h y m.1 m.2
  · intro h y m e
    exact h y ⟨m,e⟩
#print axioms insertion_result

-- An STL traversal can revisit a node. Each reference is an index into
-- the surviving nodes in this call, excluding the temporary emplace node.
def operandsAt (j : Job T W) (pre : List Event) (z : Seed)
    (refs : List (Fin (liveNodes pre z).length)) :=
  refs.map fun i => seedVectors j ((liveNodes pre z).get i)

theorem probe_path (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {pre post : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=pre++.emplace z b::post)
    (refs : List (Fin (liveNodes pre z).length))
    (len : refs.length≤2*((j.adj.kids ((invocation z).center W.robot)).length+1)) :
    let vs := operandsAt j pre z refs
    (∀ x∈vs, ∃ y∈pre.filterMap (selected false), invocation y=invocation z ∧
      x=seedVectors j y ∧ (x.bit,x.yo,x.yf)=j.adj.signature W.holes (tip y)) ∧
    keyEvents (seedVectors j z) vs≤signature T.vertices.length ∧
    ((liveNodes pre z++[z]).map fun x => nodeCells (seedVectors j x)).sum≤seenCells j := by
  intro vs
  obtain ⟨sub,space,_⟩ := emplace_space j u pre post z b cut (fun _ => []) (fun _ _ => Nat.zero_le _)
  refine ⟨?_,key_bound j (sub.subset (by simp [held])) _ (by simpa [vs,operandsAt] using len),space⟩
  intro x m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  have h := List.mem_filter.mp (List.get_mem (liveNodes pre z) i)
  exact ⟨_,h.1,of_decide_eq_true h.2,rfl,rfl⟩
#print axioms probe_path

-- KeptPath by itself cannot certify operands at even the first comparison.
theorem length_only (j : Job T W) (v : Vectors) :
    KeptPath j (fun _ => [v]) ∧
      ∀ z : Seed, ∀ refs : List (Fin (liveNodes [] z).length), operandsAt j [] z refs≠[v] := by
  refine ⟨fun z _ => by simp; omega,?_⟩
  intro z refs
  cases refs with
  | nil => simp [operandsAt]
  | cons i is => exact Fin.elim0 i
#print axioms length_only
end P2775Temporal.Scan.FinalIntegration
