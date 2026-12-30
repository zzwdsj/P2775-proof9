import RetryState
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

structure Job (T : RootedTree) (W : World) where
  adj : Adj T
  vs : T.valid W.robot
  ns : W.robot≠T.root
  va : ValidHoles T.cutTree W.holes
  ha : W.holes W.robot=true
  hi : T.vertices.length<1000

variable {W : World}

def Job.attempt (j : Job T W) (p : Trials) (B : Nat) :=
  (treePlan j.va j.vs j.ns).run (cppPolicy T.vertices.length p)
    (j.adj.start W.robot W.holes B) B

def Job.driver (j : Job T W) : Nat → Trials → Phase → Nat × Option Nat
  | 0,_,_ => (0,none)
  | fuel+1,p,s =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let r := j.attempt p B
    if bestCost r.2<infCost ∨ r.1=infCost then (1,resultOf (T.dep W.robot) r.2)
    else
      let next := j.driver fuel (updateTrials p B r.1) (nextPhase n r.1)
      (next.1+1,next.2)

theorem Job.driver_spec (j : Job T W) (lo : 80≤T.vertices.length) (fuel : Nat)
    (p : Trials) (s : Phase) (lp : p.low≤2) (hp : p.high≤3)
    (enough : rankRound p.low p.high s≤fuel) :
    Rounds T.vertices.length s p.low p.high (j.driver fuel p s).1 ∧
    Optimal T W (j.driver fuel p s).2 := by
  induction fuel generalizing p s with
  | zero => cases s <;> simp only [rankRound] at enough <;> omega
  | succ k ih =>
    rw [Job.driver]
    dsimp only
    split
    · rename_i stop
      exact ⟨.finish,j.adj.stop j.vs j.ns j.va j.ha j.hi _ _ stop⟩
    · rename_i fail
      let n := T.vertices.length
      let B := phaseBudget n s
      let E := (j.attempt p B).1
      have endB : E=B ∨ Reduced n p B E := policy_end j.hi (treePlan j.va j.vs j.ns)
        (j.adj.start W.robot W.holes B)
      have h := retry_state lo j.hi endB (fun e => fail (.inr e))
      have hi : 24*T.vertices.length<infCost := by have := j.hi; unfold infCost; omega
      obtain ⟨_,_,l,b,rank⟩ := h.step lo hi lp hp
      obtain ⟨r,o⟩ := ih (updateTrials p B E) (nextPhase n E) l b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le rank enough))
      exact ⟨.more h r,o⟩
#print axioms Job.driver_spec
end Scan
end P2775Temporal
