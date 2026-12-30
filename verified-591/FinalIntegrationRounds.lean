import FinalIntegrationSide
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def exits (r : Nat × List Nat) : Log :=
  [.test "answer<INF" (decide (bestCost r.2<infCost))] ++
    if bestCost r.2<infCost then [] else [.test "budget==INF" (decide (r.1=infCost))]

def bodyLog (j : Job T W) (a : ForwardTables) (init : Option Label) (d : StageData) :=
  let e := entries j.adj W.robot W.holes a d.2
  let f := TraceFinal.forward a init a.n (a.count targets 1) (a.count holes 1)
    1 d.1 (treePlan j.va j.vs j.ns) e.2 d.2 blank.loc
  e.1 ++ f.1 ++ match f.2 with
    | none => []
    | some z =>
      let r := z.result.1
      if bestCost r.2<infCost ∨ r.1=infCost then exits r
      else exits r ++ retryOps a.n r.1

abbrev Chunks := List (StageData × Log)
def flattenRounds (l : Chunks) :=
  l.flatMap fun x => Op.tryRound x.1.1 x.1.2 :: x.2

def chunks (j : Job T W) (a : ForwardTables) (init : Option Label) (ds : List StageData) :
    Chunks := ds.map fun d => (d,bodyLog j a init d)

theorem play_cut (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (init : Option Label) (fuel : Nat) (p : Trials) (s : Phase) :
    (TraceFinal.play j a init fuel p (phaseBudget T.vertices.length s) blank.loc []).1=
      flattenRounds (chunks j a init (Phys.stages j fuel p s)) := by
  induction fuel generalizing p s with
  | zero => rfl
  | succ k ih =>
    let B := phaseBudget T.vertices.length s
    let r := j.attempt p B
    have bud : B≤infCost := by
      have := j.hi
      unfold B
      cases s <;> simp [phaseBudget,infCost] <;> omega
    have h := (round_val j a init p B blank.loc []).trans (j.full_round u init p bud)
    have e := h
    simp only [TraceFinal.round,pre,List.nil_append] at e
    rw [TraceFinal.play,Phys.stages]
    dsimp only [bindRun]
    rw [h,(j.round_exec p B).1]
    simp only [closedRound]
    simp only [B] at e ⊢
    split
    · rename_i done
      simp only [chunks,List.map_cons,List.map_nil,flattenRounds,List.flatMap_cons,
        List.flatMap_nil,bodyLog,e,closedRound,if_pos done,TraceFinal.round,pre,
        List.nil_append,List.cons_append,List.append_nil,List.append_assoc,exits]
    · rename_i fail
      have recu := ih (updateTrials p B r.1) (nextPhase T.vertices.length r.1)
      rw [next_budget] at recu
      simp only [u.size] at e ⊢
      simp only [chunks,List.map_cons,flattenRounds,List.flatMap_cons,bodyLog,e,closedRound,
        if_neg fail,u.size,TraceFinal.round,pre,List.nil_append,List.cons_append,List.append_assoc,exits]
      simp only [B,r,chunks,flattenRounds,bodyLog,u.size,List.append_assoc,exits,List.cons_append,List.nil_append] at recu
      rw [recu]
#print axioms play_cut

theorem driver_cut (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (init : Option Label) :
    (driver j a init).1=flattenRounds (chunks j a init (roundsUsed j)) ∧
    (chunks j a init (roundsUsed j)).map Prod.fst=roundsUsed j := by
  constructor
  · unfold driver roundsUsed
    rw [u.size]
    split
    · exact play_cut j u init 9 {} .small
    · exact play_cut j u init 1 {} .last
  · simp [chunks,Function.comp_def]
#print axioms driver_cut
end P2775Temporal.Scan.FinalIntegration
