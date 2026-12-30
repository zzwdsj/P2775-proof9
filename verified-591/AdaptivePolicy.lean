import KeptRound
namespace P2775Temporal
namespace Scan
structure Trials where
  low : Nat := 0
  high : Nat := 0
  lastLow : Nat := 0
  lastHigh : Nat := 0

def cppPolicy (n : Nat) (p : Trials) : Policy := fun cs rs cur B =>
  if 80≤n ∧ (cs.head?.map Layer.idx)=some 1 ∧ n/8≤cs.length ∧ cur.length>0 ∧
      ((p.low<2 ∧ B=24*n) ∨ (p.high<3 ∧ B=infCost)) then
    let best := bestCost (cur.map fun (t,c) => c+lower rs t-cut t)
    let b := if B=infCost then adaptBound n p.high p.lastHigh best true
      else adaptBound n p.low p.lastLow best false
    if b<B-n/2 then b else B
  else B

def Reduced (n : Nat) (p : Trials) (B C : Nat) :=
  80≤n ∧ ((B=24*n ∧ p.low<2 ∧ 6*n+1≤C ∧ C<24*n-n/2) ∨
    (B=infCost ∧ p.high<3 ∧ 24*n+1≤C ∧ C<infCost-n/2))

variable {n B C : Nat} {p : Trials}

theorem policy_step (hi : n<1000) {cs rs : List Layer} {cur : Calls}
    (e : cppPolicy n p cs rs cur B=C) (lt : C<B) : Reduced n p B C := by
  unfold cppPolicy at e
  split at e
  · rename_i g
    obtain ⟨lo,_,_,_,h⟩ := g
    refine ⟨lo,?_⟩
    have small : 24*n<infCost := by unfold infCost; omega
    rcases h with ⟨a,rfl⟩|⟨a,rfl⟩
    · simp only [if_neg (Nat.ne_of_lt small)] at e
      left
      split at e
      · subst C; exact ⟨rfl,a,Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),by assumption⟩
      omega
    · simp only [if_true] at e
      right
      split at e
      · subst C; exact ⟨rfl,a,Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),by assumption⟩
      omega
  omega
#print axioms policy_step

theorem policy_end (hi : n<1000) {rs : List Layer} (q : LoopPlan rs) (L : Calls) :
    let E := (q.run (cppPolicy n p) L B).1
    E=B ∨ Reduced n p B E := by
  induction q generalizing L B with
  | last => exact .inl rfl
  | station _ _ _ ih => exact ih _
  | @chain cs tail ne pl edge q ih =>
    simp only [LoopPlan.run]
    split
    · rename_i lt
      have step := policy_step hi rfl lt
      rcases ih (B:=cppPolicy n p cs tail (switchRow (chainCalls L B cs tail)) B)
        (reduceCalls (switchRow (chainCalls L B cs tail)) tail
          (cppPolicy n p cs tail (switchRow (chainCalls L B cs tail)) B)) with e|bad
      · exact .inr (e.symm ▸ step)
      unfold Reduced at step bad
      unfold infCost at *
      omega
    · exact ih _
#print axioms policy_end
end Scan
end P2775Temporal
