import AdaptivePolicy
namespace P2775Temporal
namespace Scan
def updateTrials (p : Trials) (B E : Nat) :=
  if E<B then
    if B=infCost then {p with high:=p.high+1,lastHigh:=E}
    else {p with low:=p.low+1,lastLow:=E}
  else p

def nextPhase (n E : Nat) :=
  if E=n then Phase.medium else if E=6*n ∨ E<24*n then Phase.large else Phase.last

theorem next_budget (n E : Nat) :
    phaseBudget n (nextPhase n E)=retryBudget n E := by
  unfold nextPhase retryBudget
  by_cases a : E=n <;> by_cases b : E=6*n ∨ E<24*n <;> simp [a,b,phaseBudget]
#print axioms next_budget

theorem retry_state {n E : Nat} {s : Phase} {p : Trials} (lo : 80≤n) (hi : n<1000)
    (endB : E=phaseBudget n s ∨ Reduced n p (phaseBudget n s) E) (fail : E≠infCost) :
    let q := updateTrials p (phaseBudget n s) E
    Retry n s p.low p.high E (nextPhase n E) q.low q.high := by
  have big : 24*n<infCost := by unfold infCost; omega
  rcases endB with rfl|⟨_,⟨e,a,b,c⟩|⟨e,a,b,c⟩⟩
  · simp only [updateTrials,Nat.lt_irrefl,if_false]
    cases s with
    | small => simp [phaseBudget,nextPhase]; exact .small
    | medium =>
      rw [show nextPhase n (phaseBudget n .medium)=.large by
        simp [nextPhase,phaseBudget,show 6*n≠n by omega]]
      exact .medium
    | large =>
      rw [show nextPhase n (phaseBudget n .large)=.last by
        simp [nextPhase,phaseBudget,show 24*n≠n by omega,show 24*n≠6*n by omega]]
      exact .large
    | last => exact False.elim (fail rfl)
  · have es : s=.large := by cases s <;> simp only [phaseBudget] at e <;> first | rfl | omega
    subst s
    simp only [updateTrials,phaseBudget,if_pos (show E<24*n by omega),
      if_neg (show 24*n≠infCost by omega)]
    rw [show nextPhase n E=.large by unfold nextPhase; split <;> first | omega | split <;> first | rfl | omega]
    exact .low a b c
  · have es : s=.last := by cases s <;> simp only [phaseBudget] at e <;> first | rfl | omega
    subst s
    simp only [updateTrials,phaseBudget,if_pos (show E<infCost by omega),if_true]
    rw [show nextPhase n E=.last by unfold nextPhase; split <;> first | omega | split <;> first | rfl | omega]
    exact .high a b c
#print axioms retry_state
end Scan
end P2775Temporal
