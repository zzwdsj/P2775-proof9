import FinalIntegrationMeasured
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Project the operands INCLUDING the signed intermediate, without
-- accepting an arbitrary calc as the score of a particular element.
def scoreFields : Op → Option (List Int)
  | .calc tag xs => if tag="score" then some xs else none
  | _ => none

def scoreArgs (a : ForwardTables) (j : Nat) (x : Item) : List Int :=
  let w := x.2+a.read j x.1
  [w,(w:Int)-(x.1.a+x.1.l:Nat),x.1.b.natAbs,scoreAt a j x]

theorem score_events (a : ForwardTables) (j : Nat) (C : Option Nat) (l : Calls) (i c : Nat) :
    (scanScores a j C l i c).filterMap scoreFields=l.map (scoreArgs a j) := by
  induction l generalizing i c with
  | nil => rfl
  | cons x xs ih =>
    cases C <;> rw [scanScores] <;>
      repeat' first | split | (simp only [List.filterMap_append,ih]; rfl)
#print axioms score_events

theorem skip_conditions (l : List (String × Bool)) : (condition l).filterMap scoreFields=[] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e
    rw [condition]
    split
    · exact ih
    · rfl
#print axioms skip_conditions

def scoreGate (i n : Nat) (p : Trials) (cs : List Layer) (cur : Calls) (B : Nat) :=
  decide (80≤n ∧ i=1 ∧ i+cs.length-1≥n/8 ∧ ¬cur.isEmpty=true ∧
    ((p.low<2 ∧ B=24*n) ∨ (p.high<3 ∧ B=infCost)))

theorem limit_scores (a : ForwardTables) (i n : Nat) (p : Trials) (cs : List Layer)
    (cur : Calls) (B : Nat) :
    (limitOps a i n p cs cur B).filterMap scoreFields=
      if scoreGate i n p cs cur B then cur.map (scoreArgs a (i+cs.length-1)) else [] := by
  unfold limitOps scoreGate
  dsimp only
  split
  · rename_i h
    split
    · rename_i k
      rw [if_pos (decide_eq_true ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,k⟩)]
      simp only [List.filterMap_append,skip_conditions,score_events]
      split <;> simp [skip_conditions,scoreFields]
    · rename_i k
      simp only [decide_eq_true_eq,k,and_false,if_false]
      simp only [List.filterMap_append,skip_conditions]
      split <;> simp [skip_conditions]
  · rename_i h
    rw [if_neg (by simp only [decide_eq_true_eq]; exact fun z => h ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩)]
    exact skip_conditions _
#print axioms limit_scores

def ScoreEvents (a : ForwardTables) (n K H : Nat) (v : Part) := match v with
  | .co i B p cs tail L =>
    let j := i+cs.length-1
    let cur := outputRows i n B cs tail L
    let C := limitAt a i n p cs cur B
    let args := cur.map (scoreArgs a j)
    (limitOps a i n p cs cur B).filterMap scoreFields=
      (if scoreGate i n p cs cur B then args else []) ∧
    (∀ (k : Nat) x, cur[k]?=some x → Index k cur.length ∧ args[k]?=some (scoreArgs a j x) ∧
      ScoreRead a j tail x ∧ ∀ v∈scoreArgs a j x, Machine v) ∧
    (C<B → TrimReads a j C cur.length [] [] cur ∧
      ∃ l : Log, expand a zeroed n K H v=l++scanScores a j (some C) cur 0 0++
        [Op.vector "cur" (.resize (cur.filter fun x => decide (scoreAt a j x≤C)).length)] ∧
      (scanScores a j (some C) cur 0 0).filterMap scoreFields=args)
  | _ => True

theorem scored_part {n K H : Nat} {v : Part} (safe : checked a n K H v)
    (tr : TrimCover a n K H v) : ScoreEvents a n K H v := by
  cases v with
  | stop | last | st => trivial
  | co i B p cs tail L =>
    let j := i+cs.length-1
    let cur := outputRows i n B cs tail L
    have cap : cur.length≤36000000 := safe.2.2.2.1.1.2.2.1
    refine ⟨limit_scores ..,?_,?_⟩
    · intro k x hk
      have m : x∈cur := List.mem_of_getElem? hk
      have lt : k<cur.length := (List.getElem?_eq_some_iff.mp hk).choose
      have r := tr.1 x m
      refine ⟨by unfold Index; change 0≤(k:Int) ∧ (k:Int)<cur.length ∧ cur.length≤_; omega,
        by rw [List.getElem?_map,hk]; rfl,r,?_⟩
      obtain ⟨_,_,_,w,d,_,_,b,z,e⟩ := r
      rw [e] at z
      intro v hv
      simp only [scoreArgs,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · simpa only [Int.natCast_add] using w
      · simpa only [Int.natCast_add] using d
      · exact b
      · exact z
    · intro h
      obtain ⟨t,_,_,l,e⟩ := tr.2 h
      exact ⟨t,l,e,score_events ..⟩
#print axioms scored_part

def frontWork (n : Nat) (v : Part) :=
  match v with
  | .co _ _ _ cs _ l => if 8≤cs.length ∧ 64≤l.length then amount (frontActs n v)-2 else 0
  | _ => amount (frontActs n v)

theorem front_debit (a : ForwardTables) (n : Nat) (v : Part) : frontWork n v≤rate a n v := by
  have p (k : Nat) : amount (prefixActs .p k++[.drop .p (Phys.fresh 1 k)])=prefixCharge k := by
    rw [amount_append]
    have e := (prefix_scope .p k [] (prefixLive k) (by simp [used])).2.2
    simpa [amount] using e
  cases v with
  | stop => exact Nat.le_refl _
  | last | st => simp only [frontWork,frontActs,p,rate]; omega
  | co i B t cs tail l =>
    have h (k : Nat) : amount [.make .cache k,.drop .cache (bulk k)]-2=2*k := by
      simp only [amount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,actCost,releaseTape,
        micro,consume_join,consume_retire,bulk]
      change 1+k+(1+(_+0)+0)-2=_
      omega
    by_cases e : 8≤cs.length ∧ 64≤l.length <;>
      simp only [frontWork,frontActs,rate,e,if_true,if_false,decide_true,decide_false,
        Bool.false_eq_true,true_and,h] <;> omega
#print axioms front_debit

end P2775Temporal.Scan.FinalIntegration
