import ForwardExec
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {W : World}

def Job.roundExec (j : Job T W) (p : Trials) (B : Nat) (loc : Locations) :=
  let rs := rows T W.robot W.holes
  (treePlan j.va j.vs j.ns).exec T.vertices.length (rs.map targets).sum (rs.map holes).sum
    p (j.adj.start W.robot W.holes B) B loc

theorem Job.round_exec (j : Job T W) (p : Trials) (B : Nat) :
    let e := j.roundExec p B blank.loc
    e.result=j.attempt p B ∧ e.loc=blank.loc ∧
      Charges T.vertices.length (rows T W.robot W.holes) e.bill := by
  obtain ⟨tk,hh,_⟩ := capacity_totals j.vs j.va
  exact exec_run _ p B _ j.hi tk hh (j.first_frame B)
#print axioms Job.round_exec

structure Report where
  bills : List Nat
  answer : Option Nat
  loc : Locations

def Job.play (j : Job T W) : Nat → Trials → Phase → Locations → Report
  | 0,_,_,loc => ⟨[],none,loc⟩
  | fuel+1,p,s,loc =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let e := j.roundExec p B loc
    let r := e.result
    if bestCost r.2<infCost ∨ r.1=infCost then
      ⟨[e.bill],resultOf (T.dep W.robot) r.2,e.loc⟩
    else
      let next := j.play fuel (updateTrials p B r.1) (nextPhase n r.1) e.loc
      ⟨e.bill::next.bills,next.answer,next.loc⟩

theorem Job.play_driver (j : Job T W) (fuel : Nat) (p : Trials) (s : Phase) :
    let a := j.play fuel p s blank.loc
    (a.bills.length,a.answer)=j.driver fuel p s ∧ a.loc=blank.loc ∧
      frontCharges T.vertices.length (rows T W.robot W.holes) a.bills := by
  induction fuel generalizing p s with
  | zero => exact ⟨rfl,rfl,by intro _ m; contradiction⟩
  | succ k ih =>
    let n := T.vertices.length
    let B := phaseBudget n s
    obtain ⟨r,e,h⟩ := j.round_exec p B
    rw [Job.play,Job.driver]
    dsimp only
    rw [r,e]
    split
    · refine ⟨rfl,rfl,?_⟩
      intro c m
      rw [List.mem_singleton] at m
      exact m.symm ▸ h
    · obtain ⟨q,cl,work⟩ := ih (updateTrials p B (j.attempt p B).1) (nextPhase n (j.attempt p B).1)
      rw [← q]
      refine ⟨rfl,cl,?_⟩
      intro c m
      rcases List.mem_cons.mp m with rfl|m
      · exact h
      exact work _ m
#print axioms Job.play_driver

def Job.execute (j : Job T W) :=
  if 80≤T.vertices.length then j.play 9 {} .small blank.loc else j.play 1 {} .last blank.loc

theorem Job.execute_spec (j : Job T W) :
    let a := j.execute
    (a.bills.length,a.answer)=j.solve ∧ a.loc=blank.loc ∧
      frontCharges T.vertices.length (rows T W.robot W.holes) a.bills := by
  unfold Job.execute Job.solve
  split <;> exact j.play_driver _ _ _
#print axioms Job.execute_spec
end Scan
end P2775Temporal
