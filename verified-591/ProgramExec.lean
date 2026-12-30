import GraphRun
import EntryExec
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {W : World} {I : InputTree}

def Job.cppPlay (j : Job T W) : Nat → Trials → Phase → Locations → Report
  | 0,_,_,loc => ⟨[],none,loc⟩
  | fuel+1,p,s,loc =>
    let n := T.vertices.length
    let rs := rows T W.robot W.holes
    let B := phaseBudget n s
    let init := j.adj.entries W.robot W.holes B
    let e := (treePlan j.va j.vs j.ns).exec n (rs.map targets).sum (rs.map holes).sum p init B loc
    let r := e.result
    if bestCost r.2<infCost ∨ r.1=infCost then
      ⟨[e.bill],resultOf (T.dep W.robot) r.2,e.loc⟩
    else
      let next := j.cppPlay fuel (updateTrials p B r.1) (nextPhase n r.1) e.loc
      ⟨e.bill::next.bills,next.answer,next.loc⟩

theorem Job.cpp_play (j : Job T W) (fuel : Nat) (p : Trials) (s : Phase) (loc : Locations) :
    j.cppPlay fuel p s loc=j.play fuel p s loc := by
  induction fuel generalizing p s loc with
  | zero => rfl
  | succ k ih =>
    rw [Job.cppPlay,Job.play]
    simp only [Job.roundExec,j.adj.entries_eq j.vs j.ns j.va j.ha,ih]
#print axioms Job.cpp_play

def Job.cpp (j : Job T W) :=
  if 80≤T.vertices.length then j.cppPlay 9 {} .small blank.loc
  else j.cppPlay 1 {} .last blank.loc

theorem Job.cpp_eq (j : Job T W) : j.cpp=j.execute := by
  simp only [Job.cpp,Job.execute,Job.cpp_play]
#print axioms Job.cpp_eq

theorem Job.cpp_bounds (j : Job T W) :
    let n := T.vertices.length
    let a := j.cpp
    (a.bills.length,a.answer)=j.solve ∧ 1≤a.bills.length ∧ a.bills.length≤9 ∧
    a.loc=blank.loc ∧ Optimal T W a.answer ∧
    preprocessing n+a.bills.length*j.adj.rearBill W.robot+a.bills.sum≤10000000*(n*n)*n ∧
    peakCells n≤500*(n*n) := by
  rw [j.cpp_eq]
  exact ⟨j.execute_spec.1,j.execution_bounds⟩
#print axioms Job.cpp_bounds

noncomputable def Board.program (b : Board I W) : Option Nat :=
  if f : W.holes W.robot=true then
    match pathFrom I.g I.n I.t W.robot with
    | .hit line =>
      if line.all W.holes then some (line.length-1)
      else if ne : W.robot≠I.t then (b.job f ne).cpp.answer else none
    | _ => none
  else none

theorem Board.program_spec (b : Board I W) (B : Nat) :
    I.within W B ↔ ∃ c, b.program=some c ∧ c≤B := by
  have e : b.program=b.run := by
    unfold Board.program Board.run
    split
    · rw [I.path_spec b.start]
      dsimp only
      split
      · rfl
      split
      · rw [Job.cpp_eq]
      rfl
    rfl
  rw [e]
  exact b.run_spec B
#print axioms Board.program_spec
end Scan
end P2775Temporal
