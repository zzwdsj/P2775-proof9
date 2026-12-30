import CostFinalRounds
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

-- Only data provided by an implementation of the ordered set: its
-- comparison operands, indexed by invocation and child within each round.
def SourcePasses (j : Job T W) (ps : List PassData) :=
  ps.map Prod.fst=(roundsUsed j).map Prod.snd ∧ ∀ p∈ps, KeptPath j p.2

def loggedPasses (j : Job T W) (paths : Nat → ProbePath) :=
  (roundsUsed j).zipIdx.map fun a => (a.1.2,paths a.2)

theorem logged_passes (j : Job T W) (paths : Nat → ProbePath)
    (c : ∀ i, KeptPath j (paths i)) : SourcePasses j (loggedPasses j paths) := by
  constructor
  · unfold loggedPasses
    have aux (l : List StageData) (k : Nat) :
        ((l.zipIdx k).map fun a => (a.1.2,paths a.2)).map Prod.fst=l.map Prod.snd := by
      induction l generalizing k with
      | nil => rfl
      | cons x xs ih =>
        rw [List.zipIdx_cons,List.map_cons,List.map_cons,List.map_cons,ih]
    exact aux _ _
  intro p m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  exact c _
#print axioms logged_passes

def sourceCost (j : Job T W) (parent : Nat) (ps : List PassData) :=
  setupFee j parent + (ps.map (entryFee j)).sum +
    releaseFee (0,0) (batches j) (trims j) + frontBlocks j

-- The exact expression on the left of B368 combined_cost.
def envelope (j : Job T W) (ps : List PassData) :=
  2*forestWork j+tableFee j+(ps.map (extraEntry j)).sum+
    j.cpp.bills.length*rearEvents j+(travel (0,0) (batches j)).2+
    extraScans (batches j)+(total j).1

theorem source_debit (j : Job T W) (parent : Nat) (ps : List PassData)
    (obs : SourcePasses j ps) :
    sourceCost j parent ps≤16*envelope j ps ∧
    envelope j ps≤90081000*(T.vertices.length*T.vertices.length)*T.vertices.length := by
  have len := congrArg List.length obs.1
  rw [List.length_map,List.length_map,(rounds_eq j).1] at len
  have a := setup_fee j parent
  have b := entry_passes j ps
  rw [len] at b
  have c := release_fee (0,0) (batches j) (trims j)
  have d := (forward_total j).2
  refine ⟨?_,combined_cost j (decide (80≤T.vertices.length)) ps len obs.2⟩
  unfold sourceCost envelope
  omega
#print axioms source_debit

theorem source_certificate (j : Job T W) (parent : Nat) (ps : List PassData)
    (obs : SourcePasses j ps) :
    let n := T.vertices.length
    sourceCost j parent ps≤1441296000*(n*n)*n ∧
    (trims j).length=(batches j).length ∧
    ∀ w s, LocalSpace j w → Storage j s →
      resident j+w+s≤5*peakCells n ∧ resident j+w+s≤1572*(n*n) := by
  intro n
  obtain ⟨a,b⟩ := source_debit j parent ps obs
  refine ⟨?_,(forward_total j).1,fun _ _ ph dp => live_peak j ph dp⟩
  rw [Nat.mul_assoc 90081000] at b
  rw [Nat.mul_assoc 1441296000]
  unfold n
  omega
#print axioms source_certificate
end P2775Temporal.Scan.Phys
