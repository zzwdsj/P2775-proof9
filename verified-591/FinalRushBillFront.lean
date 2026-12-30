import FinalRushBillKeys
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem cond_len (l : List (String × Bool)) : (condition l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rcases x with ⟨s,b⟩
    cases b <;> simp [condition,ih]
#print axioms cond_len

theorem scan_len (a : ForwardTables) (j : Nat) (C : Option Nat) (xs : Calls) (i w : Nat) :
    (scanScores a j C xs i w).length = 5*xs.length+1 := by
  induction xs generalizing i w with
  | nil => rfl
  | cons x xs ih =>
    cases C <;> simp only [scanScores,List.length_append,List.length_cons,List.length_nil,ih]
    · omega
    · split <;> simp only [List.length_append,List.length_cons,List.length_nil,ih] <;> omega
#print axioms scan_len

theorem limit_len (a : ForwardTables) (i n : Nat) (p : Trials) (cs : List Layer)
    (cur : Calls) (B : Nat) :
    (limitOps a i n p cs cur B).length ≤ 11+5*cur.length := by
  have c4 (x y z w : String × Bool) : (condition [x,y,z,w]).length ≤ 4 := cond_len _
  have c2 (x y : String × Bool) : (condition [x,y]).length ≤ 2 := cond_len _
  simp only [limitOps]
  repeat' split
  all_goals
    try simp only [List.length_append,scan_len,List.length_cons,List.length_nil]
    repeat' first | apply Nat.le_trans (c4 ..) | apply Nat.le_trans (c2 ..)
    all_goals
      try
        have h := c4 ("n>=80",decide (80≤n)) ("i==1",decide (i=1))
          ("j>=n/8",decide (i+cs.length-1≥n/8)) ("!cur.empty",!cur.isEmpty)
        have l := c2 ("lowTry<2",decide (p.low<2)) ("budget==24*n",decide (B=24*n))
        have g := c2 ("highTry<3",decide (p.high<3)) ("budget==INF",decide (B=infCost))
        omega
#print axioms limit_len

theorem terminal_len (r : Layer) (B z : Nat) (xs : Calls) :
    (terminal r B z xs).1.length ≤ 10*xs.length := by
  induction xs generalizing z with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rcases x with ⟨t,v⟩
    have one : (terminalOne r B z t v).1.length ≤ 10 := by
      simp only [terminalOne]
      repeat' split
      all_goals simp only [List.length_append,List.length_cons,List.length_nil] <;> decide
    rw [terminal,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ 10]
    exact Nat.add_le_add one (ih _)
#print axioms terminal_len

theorem first_len (i : Nat) (cs : List Layer) :
    (firstOps i cs).length ≤ 2*cs.length+1 := by
  induction cs generalizing i with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := ih (i+1)
    rw [firstOps,List.length_append,List.length_cons]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega
#print axioms first_len

-- One fixed-size request block, hit/miss handling, actual walk iterations,
-- taken y steps (including save), and one exit or break, with the updated cache.
def queries (a : ForwardTables) (on : Bool) (i n B : Nat) (cs : List Layer) :
    FriendCache → List Request → Nat
  | _,[] => 0
  | c,x::xs =>
    let z := cppRead on i n cs x c
    let old := if on then c (slot n cs x) else -1
    1 + (if on then 1 else 0) + (if old<0 then
      (cppSteps i cs x.1.1 x.2).length+1+(if on then 1 else 0) else 0) +
      2*(gatePass a i B cs (x,z.1)).length+1+queries a on i n B cs z.2 xs

theorem queries_le (a : ForwardTables) (on : Bool) (i n B : Nat) (cs : List Layer)
    (c : FriendCache) (xs : List Request) :
    queries a on i n B cs c xs ≤ observedRequests a on i n B cs c xs := by
  induction xs generalizing c with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    specialize ih (cppRead on i n cs x c).2
    rw [queries,observedRequests]
    cases on <;> simp only [if_true,Bool.false_eq_true,if_false] at ih ⊢ <;> split <;> omega
#print axioms queries_le

-- frontWork already charges p and the cache payload. Advance.clear is one
-- unconditional call even when cur has size zero. Reserve, pushes, rows.clear,
-- resize and element destruction are charged by controlSpend / elementSum.
def frontExtra (a : ForwardTables) (n : Nat) : Part → Nat
  | .stop => 1
  | .last r B l => 4+(terminal r B infCost l).1.length+1
  | .st i B r rs l =>
    let t := a.count targets (i+1)
    let h := a.count holes (i+1)
    let raw := commits (stationCode r t h l)
    4+(l.map fun x => controlCharge r t h x.1).sum+2*raw.length+
      (cppSaved B rs raw).length+1
  | .co i B p cs rs l =>
    let on := decide (8≤cs.length ∧ 64≤l.length)
    let out := cppSaved B rs (cppCorridor i n B cs rs l)
    let cur := switchRow out
    let C := limitAt a i n p cs cur B
    8+cs.length+(firstOps i cs).length+cs.length+
      (if 8≤cs.length then 1 else 0)+(if on then 1 else 0)+
      queries a on i n B cs (fun _ => -1) (cppQueries i cs l)+out.length+1+
      (limitOps a i n p cs cur B).length+
      (if C<B then 4+(scanScores a (i+cs.length-1) (some C) cur 0 0).length else 0)

theorem part_le (a : ForwardTables) (n : Nat) (v : Part) :
    frontExtra a n v ≤ 12*rate a n v + (match v with | .stop => 1 | _ => 0) := by
  cases v with
  | stop => exact Nat.le_refl _
  | last r B l =>
    have := terminal_len r B infCost l
    simp only [frontExtra,rate]; omega
  | st i B r rs l => simp only [frontExtra,rate,saveCharge]; omega
  | co i B p cs rs l =>
    have f := first_len i cs
    have q := queries_le a (decide (8≤cs.length ∧ 64≤l.length)) i n B cs (fun _ => -1)
      (cppQueries i cs l)
    have m := limit_len a i n p cs (outputRows i n B cs rs l) B
    unfold outputRows at m
    simp only [frontExtra,rate,saveCharge,scan_len]
    split <;> split <;> split <;> omega
#print axioms part_le

theorem parts_le (a : ForwardTables) (n i : Nat) (p : Trials) {rs : List Layer}
    (q : LoopPlan rs) (L : Calls) (B : Nat) :
    let vs := pieces a n i p q L B
    (vs.map (frontExtra a n)).sum≤12*(vs.map (rate a n)).sum+1 := by
  have step (v : Part) (xs : List Part) (h : frontExtra a n v ≤ 12*rate a n v + 0)
      (t : (xs.map (frontExtra a n)).sum≤12*(xs.map (rate a n)).sum+1) :
      ((v::xs).map (frontExtra a n)).sum≤12*((v::xs).map (rate a n)).sum+1 := by
    simp only [List.map_cons,List.sum_cons]; omega
  induction q generalizing i p L B with
  | last =>
    rw [pieces]
    split <;> simp only [List.map_cons,List.sum_cons,List.sum_nil,List.map_nil,Nat.add_zero]
    · exact part_le a n .stop
    · exact Nat.le_trans (part_le a n _) (Nat.add_le_add_left (by decide : 0≤1) _)
  | station _ _ t ih =>
    rw [pieces]
    split
    · exact part_le a n .stop
    · exact step _ _ (part_le a n (.st _ _ _ _ _)) (ih ..)
  | chain _ _ _ t ih =>
    rw [pieces]
    split
    · exact part_le a n .stop
    · dsimp only
      split <;> exact step _ _ (part_le a n (.co _ _ _ _ _ _)) (ih ..)
#print axioms parts_le

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
