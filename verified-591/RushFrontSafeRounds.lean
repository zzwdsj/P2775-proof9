import RushFrontSafeAdds
namespace P2775Temporal.Scan.FinalIntegration.RushFrontSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {n K H i j B C : Nat} {rs cs : List Layer} {raw L : Calls}

def finished (j : Job T W) (p : Trials) (B : Nat) :=
  let r := j.attempt p B
  bestCost r.2<infCost ∨ r.1=infCost

-- There is no constructor for running out of fuel or stopping after a failure.
inductive FinishedRounds (j : Job T W) : Trials → Phase → List StageData → Prop where
  | done {p s} : finished j p (phaseBudget T.vertices.length s) →
      FinishedRounds j p s [(p,phaseBudget T.vertices.length s)]
  | more {p s tail B E q t} :
    B=phaseBudget T.vertices.length s → E=(j.attempt p B).1 →
    q=updateTrials p B E → t=nextPhase T.vertices.length E →
    ¬finished j p B → Retry T.vertices.length s p.low p.high E t q.low q.high →
    retryBudget T.vertices.length E=phaseBudget T.vertices.length t →
    rankRound q.low q.high t<rankRound p.low p.high s →
    FinishedRounds j q t tail → FinishedRounds j p s ((p,B)::tail)

theorem finish_large (j : Job T W) (lo : 80≤T.vertices.length) (fuel : Nat)
    (p : Trials) (s : Phase) (lp : p.low≤2) (hp : p.high≤3)
    (enough : rankRound p.low p.high s≤fuel) :
    FinishedRounds j p s (Phys.stages j fuel p s) := by
  induction fuel generalizing p s with
  | zero => cases s <;> simp only [rankRound] at enough <;> omega
  | succ k ih =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let E := (j.attempt p B).1
    rw [Phys.stages]
    rw [(j.round_exec p B).1]
    split
    · rename_i h; exact .done h
    · rename_i h
      have endB : E=B ∨ Reduced n p B E := policy_end j.hi (treePlan j.va j.vs j.ns)
        (j.adj.start W.robot W.holes B)
      have step := retry_state lo j.hi endB (fun e => h (.inr e))
      have big : 24*T.vertices.length<infCost := by have := j.hi; unfold infCost; omega
      obtain ⟨_,eq,l,b,rank⟩ := step.step lo big lp hp
      exact .more rfl rfl rfl rfl h step eq rank (ih _ _ l b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le rank enough)))
#print axioms finish_large

theorem finish (j : Job T W) :
    FinishedRounds j {} (if 80≤T.vertices.length then .small else .last) (roundsUsed j) := by
  unfold roundsUsed
  split
  · rename_i h; exact finish_large j h 9 {} .small (by decide) (by decide) (by decide)
  · rename_i h
    have e : (j.attempt {} infCost).1=infCost := by
      have r : (j.attempt {} infCost).1=infCost ∨ Reduced T.vertices.length {} infCost
          (j.attempt {} infCost).1 := policy_end j.hi (treePlan j.va j.vs j.ns) _
      exact r.resolve_right fun k => h k.1
    rw [Phys.stages]
    rw [(j.round_exec {} (phaseBudget T.vertices.length .last)).1]
    have z : finished j {} (phaseBudget T.vertices.length .last) := Or.inr e
    split
    · exact .done z
    · rename_i fail; exact False.elim (fail z)
#print axioms finish

theorem round_limits (j : Job T W) (fuel : Nat) (p : Trials) (s : Phase)
    (h : Limits fuel p (phaseBudget T.vertices.length s)) :
    (Phys.stages j fuel p s).length≤fuel ∧
      ∀ d∈Phys.stages j fuel p s, Limits 0 d.1 d.2 := by
  induction fuel generalizing p s with
  | zero => simp [Phys.stages]
  | succ k ih =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let E := (j.roundExec p B blank.loc).result.1
    have next := Phys.advance h j.hi E
    rw [← next_budget] at next
    have q := ih _ _ next
    have here : Limits 0 p (phaseBudget T.vertices.length s) := by unfold Limits at *; omega
    rw [Phys.stages]
    split
    · simp [here]
    · refine ⟨Nat.succ_le_succ q.1,?_⟩
      intro d m
      rcases List.mem_cons.mp m with rfl|m
      · exact here
      · exact q.2 d m
#print axioms round_limits

theorem bounds (j : Job T W) :
    (roundsUsed j).length≤9 ∧ ∀ d∈roundsUsed j, Limits 0 d.1 d.2 := by
  have := j.hi
  unfold roundsUsed
  split
  · exact round_limits j 9 {} .small (by simp [Limits,phaseBudget,infCost]; omega)
  · have t := round_limits j 1 {} .last (by simp [Limits,phaseBudget])
    exact ⟨Nat.le_trans t.1 (by decide),t.2⟩
#print axioms bounds

-- A policy can execute the scan only at the first layer, before any update.
def TrialSafe (a : ForwardTables) (n : Nat) : Part → Prop
  | .co i B p cs tail L =>
    let cur := outputRows i n B cs tail L
    let j := i+cs.length-1
    let best := cur.foldl (fun c x => min c (scoreAt a j x)) infCost
    let C := limitAt a i n p cs cur B
    C≤B ∧ (C<B → scoreGate i n p cs cur B=true ∧ Machine C) ∧
    (scoreGate i n p cs cur B=true →
      let t := if B=infCost then p.high else p.low
      let de := if t=0 then n else if t=1 then 3*n/2 else 3*n
      let floor := if B=infCost then max (24*n+1) (p.lastHigh+n/2) else max (6*n+1) (p.lastLow+n/2)
      let bd := cppTrialBound n B p best
      Machine t ∧ Machine de ∧ Machine floor ∧ Machine ((best:Int)+de) ∧ Machine bd ∧
      Machine ((B:Int)-(n/2:Nat)) ∧ Machine ((p.high:Int)+1) ∧ Machine ((p.low:Int)+1) ∧
      (C<B ↔ (bd:Int)<(B:Int)-(n/2:Nat)) ∧ (C<B → C=bd))
  | _ => True

theorem trial_safe (small : n<1000) (p : Trials) (bud : B≤infCost)
    (early : i=1 → Limits 0 p B) : TrialSafe a n (.co i B p cs rs L) := by
  let cur := outputRows i n B cs rs L
  let j := i+cs.length-1
  let best := cur.foldl (fun c x => min c (scoreAt a j x)) infCost
  have bestLe : best≤infCost := by
    have aux (l : Calls) (b : Nat) : l.foldl (fun c x => min c (scoreAt a j x)) b≤b := by
      induction l generalizing b with
      | nil => exact Nat.le_refl _
      | cons x xs ih => exact Nat.le_trans (ih _) (Nat.min_le_left ..)
    exact aux _ _
  simp only [TrialSafe,limitAt,scoreGate,decide_eq_true_eq]
  split
  · rename_i g
    have lim := early g.2.1
    have cap : cppTrialBound n B p best≤1000002997 := by
      unfold Limits infCost at lim
      unfold infCost at bestLe
      simp only [cppTrialBound,decide_eq_true_eq]
      repeat' first | omega | split
    unfold best cur j at cap bestLe
    unfold Limits infCost at lim
    change List.foldl _ infCost (outputRows i n B cs rs L) ≤ 1000000000 at bestLe
    unfold Machine
    split <;> refine ⟨by omega,fun _ => ⟨g,by omega⟩,?_⟩ <;>
      intro _ <;> repeat' first | omega | split
  · rename_i g
    exact ⟨Nat.le_refl _,by intro; omega,fun h => False.elim (g h)⟩
#print axioms trial_safe

theorem trial_parts (q : LoopPlan rs) (small : n<1000) (p : Trials)
    (pos : 0<i) (bud : B≤infCost) (early : i=1 → Limits 0 p B) :
    ∀ v∈pieces a n i p q L B, TrialSafe a n v := by
  induction q generalizing i L p B with
  | last =>
    rw [pieces]; split <;> intro v m <;> obtain rfl := List.mem_singleton.mp m <;> trivial
  | station _ _ t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; trivial
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · trivial
    exact ih p (by omega) bud (by intro; omega) _ m
  | @chain cs tail ne pl edge t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; trivial
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact trial_safe small p bud early
    have len := List.length_pos_iff.mpr ne
    split at m
    · rename_i lt
      exact ih _ (by omega) (Nat.le_trans (Nat.le_of_lt lt) bud) (by intro; omega) _ m
    · exact ih _ (by omega) bud (by intro; omega) _ m
#print axioms trial_parts

end P2775Temporal.Scan.FinalIntegration.RushFrontSafe
