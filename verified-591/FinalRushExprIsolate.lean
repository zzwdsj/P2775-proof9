import FinalRushExprWhole
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

-- Distinguish dictionary traffic from all notes (even ones in nested loops).
def cell : Op → Option (Bool × Nat × Nat)
  | .read s i x => if s="init" then some (false,i,x) else none
  | .write s i x => if s="init" then some (true,i,x) else none
  | _ => none

def Quiet (xs : Log) := xs.filterMap cell=[]

theorem quiet_iff {l : Log} : Quiet l ↔ AllIn (fun o => cell o=none) l := by
  induction l with
  | nil => exact ⟨fun _ => nil,fun _ => rfl⟩
  | cons o l ih =>
    unfold Quiet at *
    rw [List.filterMap_cons,cons]
    cases cell o <;> simp [ih]

theorem quiet_cond (p : Prop) [Decidable p] (x y : Log) :
    (if p then x else y).filterMap cell=if p then x.filterMap cell else y.filterMap cell := by
  split <;> rfl

theorem quiet_buf {R : String → List Nat → Prop} {l : Log}
    (h : AllIn (RushRearSafe.Buf R) l) (ok : ∀ s v, R s v → s≠"init") : Quiet l := by
  rw [quiet_iff]
  intro o m
  cases h o m with
  | rd r _ _ _ | wr r _ _ => simp [cell,ok _ _ r]
  | _ => rfl

theorem quiet_guard {q : Grid} {l : Log} (h : AllIn (Guard a q) l) : Quiet l := by
  rw [quiet_iff]
  intro o m
  cases h o m <;> rfl

theorem quiet_route (xs : List (Bool × Nat)) (i j : Nat) :
    (routeOps xs i j).filterMap cell=[] := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f,x⟩ := x
    cases f <;> simp [routeOps,ih,cell]

theorem quiet_collect (g : Nat → List Nat) (A : Holes) (k u p d : Nat) :
    (TraceFinal.collect g A k u p d).filterMap cell=[] := by
  induction k generalizing u p d with
  | zero => rfl
  | succ k ih =>
    rw [TraceFinal.collect,List.filterMap_append,List.filterMap_append]
    have many0 {α : Type} (l : List α) (f : α → Log) (h : ∀ x, (f x).filterMap cell=[]) :
        (l.flatMap f).filterMap cell=[] := by
      induction l <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.filterMap_append,
        List.filterMap_nil,List.nil_append]
    rw [many0 _ _ (by intro v; split <;> simp [cell,ih])]
    rfl

theorem quiet_roots (G : Adj T) (A : Holes) (name : String) (u : Nat) (skip : Option Nat) :
    (collectRoots G A name u skip).filterMap cell=[] := by
  unfold collectRoots
  rw [List.filterMap_append]
  have many0 {α : Type} (l : List α) (f : α → Log) (h : ∀ x, (f x).filterMap cell=[]) :
      (l.flatMap f).filterMap cell=[] := by
    induction l <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.filterMap_append,
      List.filterMap_nil,List.nil_append]
  rw [many0 _ _ (by intro v; simp [quiet_cond,quiet_collect,cell])]
  rfl

theorem quiet_chain (g : Nat → List Nat) (A : Holes) (fork : Bool) (p : Nat)
    (q : ChainStats) (xs : List Nat) : (chainOps g A fork p q xs).filterMap cell=[] := by
  induction xs generalizing p q with
  | nil => rfl
  | cons x xs ih => simp [chainOps,quiet_cond,cell,ih]

theorem quiet_pay {j : Job T W} {l : Log} (h : PayLog j a M B l) : Quiet l := by
  unfold Quiet
  cases h with
  | bothAt _ _ ops _ =>
    have e := quiet_buf ops (by intro s v r; cases r <;> decide)
    rw [List.filterMap_append,show _= _ from e]; rfl
  | allowed =>
    unfold firstGuard allowedTest
    dsimp only
    split <;> first | (simp [cell,quiet_cond]; done) | skip
    split <;> first | (simp [cell,quiet_cond]; done) | skip
    split <;> simp [cell,quiet_cond]
  | fit =>
    unfold fitsTest
    dsimp only
    split
    · rfl
    split <;> rfl
  | priced _ _ _ ops _ => exact quiet_buf ops (by intro s v r; cases r <;> decide)
  | budget | endA | endL | endR | endZ => rfl
  | build _ _ _ _ ap lp =>
    have e := quiet_buf ap (by intros; contradiction)
    have f := quiet_buf lp (by intros; contradiction)
    unfold Quiet at e f
    rw [List.filterMap_append,List.filterMap_append,quiet_route,e,f]; rfl
  | aTest _ h => exact quiet_guard (cons.mpr ⟨.test ..,h⟩)
  | lTest _ _ _ _ h => exact quiet_guard (cons.mpr ⟨.test ..,h⟩)
  | need => simp [probeOps,cell,quiet_cond]

theorem quiet_rear {j : Job I.tree W} {l : Log} (h : RearLog I j a M B l) : Quiet l := by
  unfold Quiet
  cases h with
  | direct _ _ p => rw [List.filterMap_append]; exact quiet_buf p (by intros; contradiction)
  | read | last => rfl
  | stage h =>
    cases h with
    | large | small => rfl
    | probe => simp [probeStart,quiet_cond,cell]
    | deep => simp [chainNote,quiet_cond,quiet_chain,quiet_roots,cell]
  | key => rw [List.filterMap_append,quiet_roots]; rfl
  | peer => exact quiet_roots ..
  | scan h =>
    cases h with
    | paid h => exact quiet_pay h
    | y0 | cost | done => rfl
    | guard =>
      unfold mTest
      dsimp only
      split
      · rfl
      split
      · rfl
      simp [quiet_cond,cell]
#print axioms quiet_iff
#print axioms quiet_cond
#print axioms quiet_buf
#print axioms quiet_guard
#print axioms quiet_route
#print axioms quiet_collect
#print axioms quiet_roots
#print axioms quiet_chain
#print axioms quiet_pay
#print axioms quiet_rear
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
