import FinalIntPrefix
import MainCppProgram
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World} {p : Trials} {fuel B n : Nat}

def Limits (fuel : Nat) (p : Trials) (B : Nat) :=
  p.low+fuel≤9 ∧ p.high+fuel≤9 ∧ p.lastHigh≤infCost ∧ p.lastLow≤infCost ∧ B≤infCost

theorem advance (h : Limits (fuel+1) p B) (hi : n<1000) (E : Nat) :
    Limits fuel (updateTrials p B E) (retryBudget n E) := by
  unfold Limits at *
  have b : retryBudget n E≤infCost := by unfold retryBudget infCost; repeat' first | split | omega
  unfold updateTrials
  repeat' first | split | (simp only; omega) | omega
#print axioms advance

theorem best_range (rs : List Layer) (cur : Calls) (start : Nat) :
    cur.foldl (fun b x => min b (cppScore rs x)) start≤start := by
  induction cur generalizing start with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
#print axioms best_range

theorem trial_range (h : Limits fuel p B) (hi : n<1000) (rs : List Layer) (cur : Calls) :
    let best := cppBest rs cur
    cppTrialBound n B p best≤1000002997 ∧
    fits32 ((best:Int)+3*n) ∧ fits32 ((p.lastHigh:Int)+n/2) ∧
    fits32 ((p.lastLow:Int)+n/2) ∧ fits32 ((B:Int)-n/2) ∧
    fits32 (24*(n:Int)+1) ∧ fits32 (6*(n:Int)+1) ∧ fits32 (3*(n:Int)) ∧
    fits32 ((p.low:Int)+1) ∧ fits32 ((p.high:Int)+1) ∧ fits32 ((infCost:Int)+4) := by
  intro best
  have hb : best≤infCost := best_range rs cur _
  unfold Limits at h
  simp only [infCost] at h hb ⊢
  refine ⟨?_,by unfold fits32; omega⟩
  simp only [cppTrialBound,infCost]
  repeat' first | split | omega
#print axioms trial_range

def CheckedPlay (j : Job T W) : Nat → Trials → Nat → Prop
  | 0,_,_ => True
  | k+1,q,b =>
    let z := j.numericRound q b
    Limits (k+1) q b ∧
    (∀ rs cur, cppTrialBound T.vertices.length b q (cppBest rs cur)≤1000002997) ∧
    Limits k z.2 (retryBudget T.vertices.length z.1.1) ∧
    (¬(bestCost z.1.2<infCost ∨ z.1.1=infCost) →
      CheckedPlay j k z.2 (retryBudget T.vertices.length z.1.1))

theorem play_safe (j : Job T W) (h : Limits fuel p B) : CheckedPlay j fuel p B := by
  induction fuel generalizing p B with
  | zero => trivial
  | succ k ih =>
    rw [CheckedPlay,j.numeric_round p h.2.2.2.2]
    have next := advance h j.hi (j.attempt p B).1
    exact ⟨h,fun rs cur => (trial_range h j.hi rs cur).1,next,fun _ => ih next⟩
#print axioms play_safe

theorem initial_safe (j : Job T W) :
    if 80≤T.vertices.length then CheckedPlay j 9 {} T.vertices.length
    else CheckedPlay j 1 {} infCost := by
  have := j.hi
  split <;> apply play_safe <;> simp [Limits,infCost] <;> omega
#print axioms initial_safe
end P2775Temporal.Scan.Phys
