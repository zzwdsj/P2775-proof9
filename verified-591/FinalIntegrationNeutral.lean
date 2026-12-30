import FinalIntegrationIssue
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable (G : Adj T) (s : Nat) (A : Holes) (M B : Nat)
theorem collect_tape (g : Nat → List Nat) (k u p d : Nat) :
    strip event (TraceFinal.collect g A k u p d)=[] := by
  induction k generalizing u p d with
  | zero => rfl
  | succ k ih =>
    simp only [TraceFinal.collect,strip_app,strip_many,strip_ite,ih]
    sweep_tape
#print axioms collect_tape

theorem roots_tape (site : String) (u : Nat) (v : Option Nat) :
    strip event (collectRoots G A site u v)=[] := by
  simp only [collectRoots,strip_app,strip_many,strip_ite,collect_tape]
  sweep_tape
#print axioms roots_tape

theorem chain_tape (g : Nat → List Nat) (b : Bool) (p : Nat) (q : ChainStats) (xs : List Nat) :
    strip event (chainOps g A b p q xs)=[] := by
  induction xs generalizing p q with
  | nil => rfl
  | cons x xs ih => rw [chainOps,strip_app,ih]; sweep_tape
#print axioms chain_tape

def actionEvt : Action → List Change
  | .inl l => strip event l
  | .inr _ => []

theorem stages_tape : strip actionEvt (stages G s A a)=[] := by
  have st (es : Log) (l : List Seed) : strip actionEvt (stage es l)=strip event es := by
    have h : strip actionEvt (l.map Sum.inr)=[] := by
      induction l <;> simp only [List.map_cons,List.map_nil,strip_cons,strip_nil,actionEvt,
        List.nil_append, *]
    rw [stage,strip_cons,h,List.append_nil]; rfl
  simp only [TraceFinal.stages,strip_app,strip_many,strip_ite,deepStage,st,chain_tape,roots_tape]
  sweep_tape
#print axioms stages_tape

theorem dispatch_tape (l : List Action) (ks : List TraceFinal.Key) :
    strip ins (dispatch G s A (atSeed G s A a M B) ks l)=strip actionEvt l := by
  induction l generalizing ks with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [dispatch,strip_app,strip_notes,strip_ite,ih,strip_cons,
      strip_nil,actionEvt,seed_tape,roots_tape,event,List.nil_append,ite_self]
#print axioms dispatch_tape

theorem entry_neutral (base : List Nat) (v : Nat → Nat) :
    strip event (issue M (direct base M (a.count holes 1) B ++
      dispatch G s A (atSeed G s A a M B) [] (stages G s A a)) v).1=[] := by
  rw [issue_tape,strip_app,dispatch_tape,stages_tape]
  simp only [direct,strip_app,strip_many,offer_tape,strip_notes,prefixOps]
  sweep_tape
#print axioms entry_neutral

def pushes (f : VecOp → Change) (i k : Nat) :=
  (List.range' i k).map fun n => f (.push n)

theorem sweep_tape_eq (v : Nat → Nat) (ts : List EntryState) (i : Nat) :
    tape (TraceFinal.sweep M v ts i).1=pushes .cur i (TraceFinal.sweep M v ts i).2.length := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    rw [TraceFinal.sweep]
    dsimp only
    split
    · simp only [tape,strip_app,List.length_cons]
      rw [show strip event _ = _ from ih (i+1)]
      simp only [pushes,List.range'_succ,List.map_cons]; rfl
    · exact ih i
#print axioms sweep_tape_eq

theorem entries_tape : tape (entries G s A a B).1=pushes .cur 0 (entries G s A a B).2.length := by
  simp only [entries,tape,strip_app,entry_neutral,List.append_nil]
  sweep_tape
  exact sweep_tape_eq .. 
#print axioms entries_tape
end P2775Temporal.Scan.FinalIntegration
