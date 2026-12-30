import FinalRushBillEntry
import FinalRushBillShell
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

abbrev Choices (j : Job T W) := Nat → SetLog j

def supplement (j : Job T W) (a : ForwardTables) (r : Choices j) (d : StageData × Nat) :=
  entryRest j a (r d.2) d.1+
    ((segments j a d.1).map (frontExtra a T.vertices.length)).sum

def newStages (j : Job T W) (a : ForwardTables) (r : Choices j) (ds : List StageData) (k : Nat) :=
  ((ds.zipIdx k).map fun d => stageSpend j a (r d.2) d.1).sum

theorem one_observed (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) : observedEntry j (woven j a B) = seenWork j a+paySpent j a B := by
  have h := spans_eq j a B
  rw [observedEntry,woven,(schedule_eq ..).1,h.2.2.1,h.2.2.2,(global_nodes j u).2.2.1]
#print axioms one_observed

theorem replace_keys (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : Choices j) (ds : List StageData) (k : Nat) :
    observedEntry j (ds.flatMap fun d => woven j a d.2) +
      ((ds.zipIdx k).map (supplement j a r)).sum =
      ds.length*seenWork j a + newStages j a r ds k ∧
    ds.length*seenWork j a ≤ observedEntry j (ds.flatMap fun d => woven j a d.2) := by
  induction ds generalizing k with
  | nil => simp [observedEntry,newStages,paid]
  | cons d ds ih =>
    specialize ih (k+1)
    simp only [List.flatMap_cons,observe_cat,one_observed j u,newStages,List.zipIdx_cons,
      List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    rw [supplement,stageSpend]
    dsimp only
    omega
#print axioms replace_keys

theorem stages_le (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : Choices j) (ds : List StageData) (k : Nat) :
    newStages j a r ds k ≤
      20*((ds.zipIdx k).map (fun d => entryCharge j a (d.1.2,bindPath j a (refs j (r d.2))))).sum+
        12*(ds.map (metered j a)).sum := by
  induction ds generalizing k with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    specialize ih (k+1)
    have h := stage_le j u (r k) d
    simp only [newStages,List.zipIdx_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega
#print axioms stages_le

-- Subtract only the original three-way, fixed-search term. All measured
-- pair charges, front local objects, DP controls and microsteps survive.
def net (j : Job T W) (a : ForwardTables) (r : Choices j) (core : Log) (v : Int)
    (out : String) (src : List Record) :=
  let ds := order j a zeroed
  observedSpend j a core v out src - ds.length*seenWork j a+
    setupExtra j a + (ds.zipIdx.map (supplement j a r)).sum

theorem reconciliation (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : Choices j) (core : Log) (v : Int) (out : String) (src : List Record)
    (e : src.flatMap fromIntervals=(order j a zeroed).flatMap fun d => woven j a d.2) :
    let ds := order j a zeroed
    ds.length*seenWork j a≤observedSpend j a core v out src ∧
    net j a r core v out src =
      setupExtra j a+newStages j a r ds 0+(ds.map (frontSpent j a)).sum+
        elementSum (decorated core v out)+controlSpend dpStart (tape core) := by
  intro ds
  have h := replace_keys j u r ds 0
  unfold ds at *
  simp only [net,observedSpend,e]
  omega
#print axioms reconciliation

theorem debit_le (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : Choices j) (core : Log) (v : Int) (out : String) (src : List Record) (parent : Nat)
    (e : src.flatMap fromIntervals=(order j a zeroed).flatMap fun d => woven j a d.2)
    (script : Script 0 (tape core) (batches j) (trims j)) :
    net j a r core v out src ≤ 20*debited j a parent core v out (fun i => refs j (r i)) := by
  rw [(reconciliation j u r core v out src e).2]
  have h := stages_le j u r (order j a zeroed) 0
  have f := observed_front j a (order j a zeroed)
  have s := scalar_debit script dpStart
  have t := setup_le j a parent
  simp only [debited,bills,List.map_map,Function.comp_def]
  omega
#print axioms debit_le

theorem all_debits (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : Choices j) (core : Log) (v : Int) (out : String) (src : List Record) (parent : Nat)
    (e : src.flatMap fromIntervals=(order j a zeroed).flatMap fun d => woven j a d.2)
    (script : Script 0 (tape core) (batches j) (trims j))
    (h : Debits j a parent core v out) :
    let n := T.vertices.length
    BoundComparisons j a (fun i => refs j (r i)) ∧
    net j a r core v out src ≤ 28825920000*(n*n)*n := by
  intro n
  obtain ⟨cmp,_,_,lim⟩ := h (fun i => refs j (r i))
  refine ⟨cmp,Nat.le_trans (debit_le j u r core v out src parent e script) ?_⟩
  simpa only [Nat.mul_assoc,show (28825920000:Nat)=20*1441296000 by decide]
    using Nat.mul_le_mul_left 20 lim
#print axioms all_debits

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
