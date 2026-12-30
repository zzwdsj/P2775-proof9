import FinalRushBillRear
import FinalRushBillFront
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem count_init (M : Nat) : (initStates M).length=6*M*M := by
  have many {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
      (h : ∀ x, (f x).length=n) : (xs.flatMap f).length=xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold initStates
  rw [many _ _ (M*M) (by intro j; rw [many _ _ M (by intro a; simp),List.length_range]),
    List.length_range,Nat.mul_assoc]
#print axioms count_init

theorem sweep_exact (M : Nat) (v : Nat → Nat) (xs : List EntryState) (n : Nat) :
    let z := TraceFinal.sweep M v xs n
    z.1.length=2*xs.length+1+2*z.2.length ∧ z.2.length≤xs.length := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons t xs ih =>
    have h := ih n
    have k := ih (n+1)
    simp only [TraceFinal.sweep]
    split <;> simp only [List.length_append,List.length_cons,List.length_nil,pre] <;> omega
#print axioms sweep_exact

def sweepSpend (j : Job T W) (a : ForwardTables) (B : Nat) :=
  let M := entryWidth j a
  let st := (issue M ((entrySpans j a B).flatMap emitted) (fun _ => infCost)).2
  let z := TraceFinal.sweep M st (initStates M) 0
  z.1.length-z.2.length + 6*(M+1)

theorem sweep_le (j : Job T W) (a : ForwardTables) (B : Nat) :
    let M := entryWidth j a
    sweepSpend j a B≤3*(6*M*M)+1+6*(M+1) := by
  intro M
  have h := sweep_exact M (issue M ((entrySpans j a B).flatMap emitted)
    (fun _ => infCost)).2 (initStates M) 0
  rw [count_init] at h
  unfold M at h
  simp only [sweepSpend,M]
  omega
#print axioms sweep_le

theorem local_amount (k b : Nat) :
    amount (openEntry k b ++ closeEntry k b)=2+2*k+life b 1+prefixCharge (b+1) := by
  have p := (prefix_scope .p (b+1) [] (prefixLive (b+1)) (by simp [used])).2.2
  have c := (local_life b 1).2.2.2.2
  have e : consumed (releaseTape (bulk k))=k := by
    rw [releaseTape,micro,consume_join,consume_retire]; exact Nat.add_zero _
  simp only [openEntry,closeEntry,amount_append]
  have small (x y z : Act) : amount [x,y,z]=actCost x+actCost y+actCost z := by
    simp [amount,Nat.add_assoc]
  simp only [small,actCost,e] at p ⊢
  omega
#print axioms local_amount

def entryLocal (j : Job T W) (a : ForwardTables) (B : Nat) :=
  amount ((entriesFlow j a B).flatMap entryActs)

theorem entry_local (j : Job T W) (a : ForwardTables) (B : Nat) :
    let M := entryWidth j a
    entryLocal j a B=2+2*(6*M*M)+life (baseSize j-1) 1+prefixCharge (baseSize j) := by
  intro M
  rw [entryLocal,(entries_owned j a B).1,local_amount]
  simp [baseSize,M]
#print axioms entry_local

def retrySpend (j : Job T W) (d : StageData) :=
  let r := j.attempt d.1 d.2
  1+(exits r).length+
    if bestCost r.2<infCost ∨ r.1=infCost then 0 else (retryOps T.vertices.length r.1).length

theorem retry_le (j : Job T W) (d : StageData) : retrySpend j d≤7 := by
  simp only [retrySpend,exits,retryOps]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil] <;> decide
#print axioms retry_le

-- Missing entry events plus actual round control. The sweep's cur.push is
-- already counted by controlSpend. The four header blocks include H,M and
-- bindings of the two capture objects. Objects are retired by entryLocal.
def entryRest (j : Job T W) (a : ForwardTables) (r : SetLog j) (d : StageData) :=
  let B := d.2
  4+entryLocal j a B+sweepSpend j a B+directSpend j a B+forksSpend j a B r+
    ((sections j a (entryWidth j a) B).map (missingGrid j a B)).sum+keySpend j a r+retrySpend j d

theorem pay_le (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) :
    let xs := (attemptsM j a).flatMap issued
    paySpent j a B ≤ (xs.map (ticketCharge j B)).sum+4*(xs.map (paidPairs j a B)).sum := by
  have eq (xs : List Ticket) :
      (xs.map (payLimit j a B)).sum=(xs.map (ticketCharge j B)).sum+
        4*(xs.map (paidPairs j a B)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,payLimit]; omega
  simp only [(visits_eq j u).2.1,← eq]
  exact (sections_measured j u B).2
#print axioms pay_le

def stageSpend (j : Job T W) (a : ForwardTables) (r : SetLog j) (d : StageData) :=
  paySpent j a d.2+entryRest j a r d+
    ((segments j a d).map (frontExtra a T.vertices.length)).sum

theorem stage_le (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : SetLog j) (d : StageData) :
    stageSpend j a r d ≤
      20*entryCharge j a (d.2,bindPath j a (refs j r))+12*metered j a d := by
  have p := pay_le j u d.2
  have e := entry_local j a d.2
  have s := sweep_le j a d.2
  have k := key_bound j u r
  have g := grids_le j u d.2
  have w := rear_le j u d.2 r
  have t := retry_le j d
  have f := parts_le a T.vertices.length 1 d.1 (treePlan j.va j.vs j.ns) (inputCalls j a d) d.2
  change ((segments j a d).map (frontExtra a T.vertices.length)).sum ≤ 12*metered j a d+1 at f
  simp only [stageSpend,entryRest,entryCharge,workRear,life_eq,entryWidth] at p e s g w ⊢
  omega
#print axioms stage_le

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
