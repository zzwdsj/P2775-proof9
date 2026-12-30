import MainCppRun
import MainCppXor
import CountedEntry
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {W : World} {I : InputTree}

def Adj.xorEntries (G : Adj T) (s : Nat) (A : Holes) (B : Nat) :=
  let base := G.sideDepths A s ++ [0]
  let M := min ((G.sideDepths A s).length+1+2) ((rows T s A).map targets).sum+1
  let seeds := (if 3≤(G.g s).length then (G.kids s).map Seed.child ++
    (if T.par s≠T.root then (G.kids s).map Seed.probe else []) else []) ++ G.cppDeep s
  let kept := firstOnly (G.seenKey A) [] (seeds.filter (probeGuard T s A))
  readInit M ((directCalls base).filter (checkOffer M B (rows T s A) true) ++
    kept.flatMap fun z => (G.countedTickets s A z).flatMap (G.process s A B))

theorem Job.xor_entries (j : Job T W) (B : Nat) :
    j.adj.xorEntries W.robot W.holes B=j.adj.start W.robot W.holes B := by
  rw [← j.adj.entries_eq j.vs j.ns j.va j.ha,← j.adj.counted_entries j.vs j.ns]
  unfold Adj.xorEntries
  rw [j.adj.cpp_deep j.vs j.ns]
  rfl
#print axioms Job.xor_entries

def Job.numericRound (j : Job T W) (p : Trials) (B : Nat) :=
  (treePlan j.va j.vs j.ns).cppRun T.vertices.length 1 p (j.adj.xorEntries W.robot W.holes B) B

theorem Job.numeric_round (j : Job T W) (p : Trials) {B : Nat} (bud : B≤infCost) :
    j.numericRound p B=(j.attempt p B,updateTrials p B (j.attempt p B).1) := by
  rw [Job.numericRound,j.xor_entries]
  exact ((treePlan j.va j.vs j.ns).cpp_run (j.cpp_at B) bud p p (fun _ => rfl)).1
#print axioms Job.numeric_round

def Job.numericPlay (j : Job T W) : Nat → Trials → Nat → Nat × Option Nat
  | 0,_,_ => (0,none)
  | fuel+1,p,B =>
    let z := j.numericRound p B
    if bestCost z.1.2<infCost ∨ z.1.1=infCost then (1,resultOf (T.dep W.robot) z.1.2)
    else
      let next := j.numericPlay fuel z.2 (retryBudget T.vertices.length z.1.1)
      (next.1+1,next.2)

theorem Job.numeric_play (j : Job T W) (fuel : Nat) (p : Trials) (s : Phase) :
    j.numericPlay fuel p (phaseBudget T.vertices.length s)=j.driver fuel p s := by
  induction fuel generalizing p s with
  | zero => rfl
  | succ k ih =>
    have bud : phaseBudget T.vertices.length s≤infCost := by
      have := j.hi
      cases s <;> simp [phaseBudget,infCost] <;> omega
    rw [Job.numericPlay,j.numeric_round p bud,Job.driver]
    simp only [← next_budget,ih]
#print axioms Job.numeric_play

def Job.numeric (j : Job T W) :=
  if 80≤T.vertices.length then j.numericPlay 9 {} T.vertices.length
  else j.numericPlay 1 {} infCost

theorem Job.numeric_eq (j : Job T W) : j.numeric=j.solve := by
  unfold Job.numeric Job.solve
  split
  · exact j.numeric_play 9 {} .small
  · exact j.numeric_play 1 {} .last
#print axioms Job.numeric_eq

noncomputable def Board.numeric (b : Board I W) : Option Nat :=
  if f : W.holes W.robot=true then
    match pathFrom I.g I.n I.t W.robot with
    | .hit line =>
      if line.all W.holes then some (line.length-1)
      else if ne : W.robot≠I.t then (b.job f ne).numeric.2 else none
    | _ => none
  else none

theorem Board.numeric_eq (b : Board I W) : b.numeric=b.program := by
  unfold Board.numeric Board.program
  split
  · rename_i f
    rw [I.path_spec b.start]
    dsimp only
    split
    · rfl
    split
    · rename_i ne
      have e := (b.job f ne).cpp_bounds.1
      rw [Job.numeric_eq,← e]
    rfl
  rfl
#print axioms Board.numeric_eq

theorem Board.numeric_spec (b : Board I W) (B : Nat) :
    I.within W B ↔ ∃ c, b.numeric=some c ∧ c≤B := by
  rw [b.numeric_eq]
  exact b.program_spec B
#print axioms Board.numeric_spec
end Scan
end P2775Temporal
