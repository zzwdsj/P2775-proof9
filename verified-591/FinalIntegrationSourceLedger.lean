import FinalIntegrationSourceRun
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def openEntry (size b : Nat) : List Act :=
  [.make .init size,.make .base b,.append .base (bulk b) 1] ++ prefixActs .p (b+1)

def closeEntry (size b : Nat) : List Act :=
  [.drop .p (Phys.fresh 1 (b+1)),.drop .base (Phys.fresh b 1),.drop .init (bulk size)]

def entryActs : Record → List Act
  | .entryOpen k n => openEntry k n
  | .entryClose k n => closeEntry k n
  | _ => []

theorem entries_owned (j : Job T W) (a : ForwardTables) (B : Nat) :
    let M := entryWidth j a
    let b := (j.adj.sideDepths W.holes W.robot).length
    let K := 6*M*M+4*(b+1)+prefixLive (b+1)
    let acts := (entriesFlow j a B).flatMap entryActs
    acts=openEntry (6*M*M) b++closeEntry (6*M*M) b ∧ Scope K [] acts [] := by
  intro M b K acts
  let size := 6*M*M
  have nil (l : List Interval) : (l.map Record.interval).flatMap entryActs=[] := by
    induction l <;> simp_all only [List.map_nil,List.flatMap_nil,List.map_cons,List.flatMap_cons,
      entryActs,List.nil_append]
  have eq : acts=openEntry size b++closeEntry size b := by
    simp only [acts,entriesFlow,List.flatMap_append,nil,List.flatMap_cons,List.flatMap_nil,
      entryActs,List.nil_append,List.append_nil,M,b,size]
  refine ⟨eq,?_⟩
  rw [eq]
  let s : Heap := [(.base,Phys.fresh b 1),(.init,bulk size)]
  have lim : size+4*(b+1)+prefixLive (b+1)≤K := Nat.le_refl _
  have ok : used s+prefixLive (b+1)≤K := by
    have cap := (local_life b 1).2.2.2.1
    change (Phys.fresh b 1).cap+(size+0)+_≤K
    omega
  obtain ⟨pref,le,_⟩ := prefix_scope .p (b+1) s K ok
  have beginRun : Scope K [] [.make .init size,.make .base b,.append .base (bulk b) 1] s :=
    .step (.make _ _ (by change 0+size≤K; omega))
      (.step (.make _ _ (by change size+0+b≤K; omega))
        (.step (.grow _ _ _ (4*(b+1)) (by change size+0+_≤K; omega) (local_life b 1).1)
          (.nil (by change used s≤K; omega))))
  exact (beginRun.join pref).join
    (.step (.drop _ _ (by omega) (local_life 1 (b+1)).2.1)
      (.step (.drop _ _ (by change used s≤K; omega) (local_life b 1).2.1)
        (.step (.drop _ _ (by change size+0≤K; omega) (local_life size 0).2.1)
          (.nil (Nat.zero_le _)))))
#print axioms entries_owned

def observedEntry (j : Job T W) (l : List Interval) :=
  let s := l.map Interval.span
  ((s.flatMap nodePart).map (nodeWork j)).sum+paid s

theorem observe_cat (j : Job T W) (x y : List Interval) :
    observedEntry j (x++y)=observedEntry j x+observedEntry j y := by
  simp only [observedEntry,List.map_append,List.flatMap_append,sum_append,paid_cat]
  omega
#print axioms observe_cat

theorem entry_measured (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) : observedEntry j (woven j a B)≤4*entryLessKeys j a B := by
  have e := (schedule_eq (entryWidth j a) (entrySpans j a B) (fun _ => infCost)).1
  have h := spans_eq j a B
  rw [observedEntry,woven,e,h.2.2.1,h.2.2.2,(global_nodes j u).2.2.1]
  have bill := (sections_measured j u B).2
  have sum (xs : List Ticket) :
      (xs.map (payLimit j a B)).sum=(xs.map (ticketCharge j B)).sum+
        4*(xs.map (paidPairs j a B)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,payLimit]; omega
  rw [sum] at bill
  simp only [entryLessKeys,workRear,(visits_eq j u).2.1]
  omega
#print axioms entry_measured

def frontSpent (j : Job T W) (a : ForwardTables) (d : StageData) :=
  ((segments j a d).map (frontWork T.vertices.length)).sum

theorem observed_front (j : Job T W) (a : ForwardTables) (ds : List StageData) :
    (ds.map (frontSpent j a)).sum≤(ds.map (metered j a)).sum := by
  have aux (xs : List Part) : (xs.map (frontWork T.vertices.length)).sum≤
      (xs.map (rate a T.vertices.length)).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact Nat.add_le_add (front_debit ..) ih
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih => exact Nat.add_le_add (aux _) ih
#print axioms observed_front

theorem observed_rounds (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (ds : List StageData) (f : Nat → ProbePath) :
    observedEntry j (ds.flatMap fun d => woven j a d.2)≤
      4*((bills ds f).map fun p => entryLessKeys j a p.1).sum := by
  unfold bills
  generalize 0=k
  induction ds generalizing k with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    rw [List.flatMap_cons,observe_cat,List.zipIdx_cons,List.map_cons,List.map_cons,List.sum_cons]
    have e := entry_measured j u d.2
    have r := ih (k+1)
    dsimp only
    omega
#print axioms observed_rounds

-- Only the named, executed components enter this sum. In particular no
-- "unspent" term, trial allowance or whole-station tariff is a summand.
def observedSpend (j : Job T W) (a : ForwardTables) (core : Log) (v : Int) (out : String)
    (source : List Record) :=
  observedEntry j (source.flatMap fromIntervals)+
  ((order j a zeroed).map (frontSpent j a)).sum+
  elementSum (decorated core v out)+controlSpend dpStart (tape core)

theorem measured_total (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (parent : Nat) (core : Log) (v : Int) (out : String) (source : List Record)
    (eq : source.flatMap fromIntervals=(order j a zeroed).flatMap (fun d => woven j a d.2)) :
    observedSpend j a core v out source≤4*reduced j a parent core v out := by
  have e := observed_rounds j u (order j a zeroed) (fun _ => bindPath j a (treeRefs j))
  have f := observed_front j a (order j a zeroed)
  simp only [observedSpend,eq,reduced]
  omega
#print axioms measured_total

end P2775Temporal.Scan.FinalIntegration
