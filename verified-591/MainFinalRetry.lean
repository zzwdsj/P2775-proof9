import MainFinalEntry
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {T : RootedTree} {W : World} {a : ForwardTables}

-- No fictitious final round. Exhaustion is a fault like a failed physical read.
def Job.strictPlay (j : Job T W) (a : ForwardTables) (init : Option Label) :
    Nat → Trials → Nat → Locations → Calls → Option (Nat × Option Nat)
  | 0,_,_,_,_ => none
  | fuel+1,p,B,loc,cur => do
    let z ← j.fullRound a init p B loc cur
    let r := z.result.1
    if bestCost r.2<infCost ∨ r.1=infCost then some (1,resultOf a.D r.2)
    else
      let nx ← j.strictPlay a init fuel z.result.2 (retryBudget a.n r.1) z.loc z.cur
      some (nx.1+1,nx.2)

theorem Job.strict_large (j : Job T W)
    (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) (init : Option Label)
    (lo : 80≤T.vertices.length) (fuel : Nat) (p : Trials) (s : Phase)
    (lp : p.low≤2) (hp : p.high≤3) (enough : rankRound p.low p.high s≤fuel) :
    j.strictPlay a init fuel p (phaseBudget T.vertices.length s) blank.loc []=
      some (j.driver fuel p s) := by
  have d : a.D=T.dep W.robot := by
    have e := u.stop
    simp only [rows,List.length_map,List.length_range'] at e
    omega
  induction fuel generalizing p s with
  | zero => cases s <;> simp only [rankRound] at enough <;> omega
  | succ k ih =>
    have hi : 24*T.vertices.length<infCost := by have := j.hi; unfold infCost; omega
    have bud : phaseBudget T.vertices.length s≤infCost := by
      cases s <;> simp only [phaseBudget] <;> omega
    rw [Job.strictPlay,j.full_round u init p bud,Job.driver]
    simp only [Option.bind_eq_bind,Option.some_bind,closedRound,u.size,d]
    split
    · rfl
    · rename_i fail
      let n := T.vertices.length
      let B := phaseBudget n s
      let E := (j.attempt p B).1
      have endB : E=B ∨ Reduced n p B E := policy_end j.hi (treePlan j.va j.vs j.ns)
        (j.adj.start W.robot W.holes B)
      have step := retry_state lo j.hi endB (fun e => fail (.inr e))
      obtain ⟨_,eq,l,h,rank⟩ := step.step lo hi lp hp
      have recu := ih (updateTrials p B E) (nextPhase n E) l h
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le rank enough))
      rw [← eq] at recu
      rw [recu]
      rfl
#print axioms Job.strict_large

theorem Job.strict_small (j : Job T W)
    (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) (init : Option Label)
    (small : ¬80≤T.vertices.length) :
    j.strictPlay a init 1 {} infCost blank.loc []=some (j.driver 1 {} .last) := by
  have d : a.D=T.dep W.robot := by
    have e := u.stop
    simp only [rows,List.length_map,List.length_range'] at e
    omega
  have endB : (j.attempt {} infCost).1=infCost := by
    have e := policy_end (p:={}) (B:=infCost) j.hi (treePlan j.va j.vs j.ns)
      (j.adj.start W.robot W.holes infCost)
    exact e.resolve_right (fun h => small h.1)
  rw [Job.strictPlay,j.full_round u init _ (Nat.le_refl _),Job.driver]
  simp only [phaseBudget,Option.bind_eq_bind,Option.some_bind,closedRound,d,endB,or_true,if_true]
#print axioms Job.strict_small

def Job.strict (j : Job T W) (a : ForwardTables) (init : Option Label) :=
  if 80≤a.n then j.strictPlay a init 9 {} a.n blank.loc []
  else j.strictPlay a init 1 {} infCost blank.loc []

theorem Job.strict_eq (j : Job T W)
    (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) (init : Option Label) :
    j.strict a init=some j.numeric := by
  rw [Job.strict,u.size,j.numeric_eq,Job.solve]
  split
  · rename_i lo
    exact j.strict_large u init lo 9 {} .small (by decide) (by decide) (by decide)
  · exact j.strict_small u init (by assumption)
#print axioms Job.strict_eq
end Scan
end P2775Temporal
