import FinalRound
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

theorem run_limit {rs : List Layer} (p : LoopPlan rs) (policy : Policy)
    (L : Calls) (B : Nat) :
    ∀ v∈(p.run policy L B).2, v≤(p.run policy L B).1 := by
  induction p generalizing L B with
  | last h =>
    simp only [LoopPlan.run,endCalls]
    intro v m
    obtain ⟨⟨t,c⟩,_,a⟩ := List.mem_flatMap.mp m
    exact of_decide_eq_true (List.mem_filter.mp a).2
  | station _ _ _ ih => exact ih _ _
  | chain _ _ _ _ ih => simp only [LoopPlan.run]; split <;> exact ih _ _
#print axioms run_limit

theorem run_stop {rs : List Layer} (p : LoopPlan rs) (policy : Policy)
    (L : Calls) (B : Nat) :
    let res := p.run policy L B
    (bestCost res.2<infCost ∨ res.1=infCost) →
    (bestCost res.2<infCost ∧ bestCost res.2≤res.1 ∨ res.1=infCost) := by
  intro res h
  rcases h with low|last
  · obtain ⟨v,m,le⟩ := (best_iff res.2 low).mp (Nat.le_refl _)
    have hv : v≤res.1 := run_limit p policy L B v m
    have := (best_iff res.2 (show v<infCost by omega)).mpr ⟨v,m,Nat.le_refl _⟩
    exact .inl ⟨low,by omega⟩
  exact .inr last
#print axioms run_stop

theorem stop_optimal {W : World} {B : Nat} (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (hi : T.vertices.length<1000) (skip : EntryState → Nat → Prop)
    (policy : Policy) (L : Calls)
    (init : pricesOf L=cheapest (entriesFor T W.robot W.holes B skip)) :
    let res := (treePlan va vs ns).run policy L B
    (bestCost res.2<infCost ∨ res.1=infCost) →
    Optimal T W (resultOf (T.dep W.robot) res.2) :=
  fun stop => final_round vs ns va ha hi skip policy L init (run_stop _ _ _ _ stop)
#print axioms stop_optimal
end Scan
end P2775Temporal
