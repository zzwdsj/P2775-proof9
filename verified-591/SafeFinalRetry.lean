import SafeFinalRun
import SafeFinalTables
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

variable {T : RootedTree} {W : World} {a : ForwardTables}

def RetrySafe (j : Job T W) (a : ForwardTables) : Nat → Trials → Nat → Prop
  | 0,_,_ => True
  | k+1,p,B =>
    let L := j.adj.entryAt W.robot W.holes a B
    let z := j.numericRound p B
    Limits (k+1) p B ∧ L.length ≤ 6000000 ∧
    RunSafe a a.n (a.count targets 1) (a.count holes 1) 1 p (treePlan j.va j.vs j.ns) L B ∧
    (∀ init, j.fullRound a init p B blank.loc []=some (closedRound z)) ∧
    (∀ tail cur, let best := cppBest tail cur
                 cppTrialBound a.n B p best ≤ 1000002997 ∧
                 Machine ((best:Int)+3*a.n) ∧ Machine ((p.lastHigh:Int)+a.n/2) ∧
                 Machine ((p.lastLow:Int)+a.n/2) ∧ Machine ((B:Int)-a.n/2) ∧
                 Machine ((p.low:Int)+1) ∧ Machine ((p.high:Int)+1)) ∧
    (bestCost z.1.2<infCost → Machine ((bestCost z.1.2:Int)+a.D)) ∧
    (¬(bestCost z.1.2<infCost ∨ z.1.1=infCost) →
      RetrySafe j a k z.2 (retryBudget a.n z.1.1))

theorem retry_safe (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {fuel B : Nat} {p : Trials} (h : Limits fuel p B) : RetrySafe j a fuel p B := by
  induction fuel generalizing p B with
  | zero => trivial
  | succ k ih =>
    have bud := h.2.2.2.2
    have hi := j.hi
    have width : initWidth T W.robot W.holes ≤ 999 := by
      have := (capacity_totals j.vs j.va).1
      unfold initWidth; omega
    have cap := Nat.mul_le_mul width width
    have start := j.entry_at u bud
    rw [j.xor_entries] at start
    rw [RetrySafe]
    refine ⟨h,?_,?_,?_,?_,?_,?_⟩
    · rw [start,Adj.start,startCalls]
      exact Nat.le_trans (friend_read _ _) (by omega)
    · rw [start,u.size,u.counts,u.counts]
      exact run_safe _ (j.cpp_at B) u bud p
    · intro init
      rw [j.numeric_round p bud]; exact j.full_round u init p bud
    · intro tail cur
      rw [u.size]
      obtain ⟨a,b,c,d,e,_,_,_,l,r,_⟩ := trial_range h hi tail cur
      exact ⟨a,b,c,d,e,l,r⟩
    · intro lt
      have e := u.stop
      have s := suffix_size (rows T W.robot W.holes)
      have := (capacity_totals j.vs j.va).1
      unfold infCost at lt
      unfold Machine; omega
    · rw [u.size,j.numeric_round p bud]
      intro _
      exact ih (advance h hi _)
#print axioms retry_safe

theorem numeric_result (j : Job T W) (fuel : Nat) (p : Trials) (B : Nat) :
    Machine (returnCode (j.numericPlay fuel p B).2) := by
  induction fuel generalizing p B with
  | zero => simp [Job.numericPlay,returnCode,Machine]
  | succ k ih =>
    rw [Job.numericPlay]
    split
    · dsimp only [resultOf]
      split
      · rename_i h
        have := depth_size j.vs
        have := j.hi
        unfold infCost at h
        simp only [returnCode,Machine]; omega
      · simp [returnCode,Machine]
    · exact ih _ _
#print axioms numeric_result
end P2775Temporal.Scan.Phys
