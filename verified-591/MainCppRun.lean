import MainCppFrame
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {i n K H B : Nat} {rs : List Layer} {L : Calls}

-- Calls are the values before Row::add. The storage boundary is switchRow.
-- The third component is updated at the shrinking segment, including on success.
def LoopPlan.cppRun (n i : Nat) (p : Trials) {rs : List Layer} (q : LoopPlan rs)
    (L : Calls) (B : Nat) : (Nat × List Nat) × Trials :=
  if L.isEmpty then ((B,[]),p) else
  match q with
  | .last (r:=r) _ => ((B,cppTerminal r B L),p)
  | .station (r:=r) (rs:=tail) _ _ t =>
    let saved := cppSaved B tail (cppStation r tail L)
    t.cppRun n (i+1) p (switchRow saved) B
  | .chain (cs:=cs) (rs:=tail) _ _ _ t =>
    let saved := cppSaved B tail (cppCorridor i n B cs tail L)
    let cur := switchRow saved
    let C := cppLimit i n p cs tail cur B
    if C<B then t.cppRun n (i+cs.length) (updateTrials p B C) (cppTrim tail C cur) C
    else t.cppRun n (i+cs.length) p cur B

theorem cpp_run_empty (q : LoopPlan rs) (n i B : Nat) (p : Trials) :
    q.cppRun n i p [] B=((B,[]),p) := by
  cases q <;> rw [LoopPlan.cppRun] <;> rfl
#print axioms cpp_run_empty

theorem cpp_current_limit {cs : List Layer} (pos : 0<i) (o : Consecutive i cs) (ne : cs≠[])
    (n : Nat) (p p' : Trials) (same : i=1 → p=p') (rs : List Layer) (cur : Calls) (B : Nat) :
    cppLimit i n p cs rs cur B=cppPolicy n p' cs rs cur B := by
  by_cases h : i=1
  · rw [same h,cpp_limit o ne]
  rw [← cpp_limit o ne,cpp_limit_late (by omega : 1<i),cpp_limit_late (by omega : 1<i)]
#print axioms cpp_current_limit

theorem LoopPlan.cpp_run (q : LoopPlan rs) (a : CppAt n K H i rs L) (bud : B≤infCost)
    (p p' : Trials) (same : i=1 → p=p') :
    let z := q.run (cppPolicy n p') L B
    q.cppRun n i p L B=(z,updateTrials p B z.1) ∧ (1<i → z.1=B) := by
  induction q generalizing i L B p with
  | @last r _ =>
    cases L with
    | nil => simp [cpp_run_empty,empty_exit,updateTrials]
    | cons x xs =>
      simp only [LoopPlan.cppRun,List.isEmpty_cons,Bool.false_eq_true,if_false,
        cpp_terminal (a.sorted r (.head _)),LoopPlan.run]
      simp [updateTrials]
  | @station r tail g bit q ih =>
    cases L with
    | nil => simp [cpp_run_empty,empty_exit,updateTrials]
    | cons x xs =>
      obtain ⟨saved,after⟩ := a.station g bit bud
      have pos := a.pos
      obtain ⟨e,late⟩ := ih after bud p (by intro; omega)
      simp only [LoopPlan.cppRun,List.isEmpty_cons,Bool.false_eq_true,if_false,saved,LoopPlan.run]
      exact ⟨e,fun _ => late (by omega)⟩
  | @chain cs tail ne pl edge q ih =>
    cases L with
    | nil => simp [cpp_run_empty,empty_exit,updateTrials]
    | cons x xs =>
      obtain ⟨saved,after,_⟩ := a.chain ne pl bud
      have pos := a.pos
      have len : 0<cs.length := by
        cases cs with
        | nil => contradiction
        | cons => simp
      have later : 1<i+cs.length := by omega
      have ord := cpp_order_left a.order
      let cur := switchRow (chainCalls (x::xs) B cs tail)
      let C := cppPolicy n p' cs tail cur B
      have eq := cpp_current_limit pos ord ne n p p' same tail cur B
      simp only [LoopPlan.cppRun,List.isEmpty_cons,Bool.false_eq_true,if_false,saved,
        cpp_current_limit pos ord ne n p p' same,LoopPlan.run,cpp_trim]
      split
      · rename_i lt
        have lim : C<B := lt
        obtain ⟨e,late⟩ := ih (after.reduce C) (by omega : C≤infCost) (updateTrials p B C)
          (by intro; omega)
        have fin := late later
        rw [fin] at e
        simp only [updateTrials,Nat.lt_irrefl,if_false] at e
        constructor
        · rw [fin]; exact e
        · intro h
          rw [cpp_limit_late h] at eq
          exact False.elim (Nat.lt_irrefl B (eq.symm ▸ lim))
      · obtain ⟨e,late⟩ := ih after bud p (by intro; omega)
        exact ⟨e,fun _ => late later⟩
#print axioms LoopPlan.cpp_run
end Scan
end P2775Temporal
