import FinalIntegrationReplay
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Keep both the site and the actual operand, including the old push index.
inductive Change where
  | row (op : VecOp)
  | cur (op : VecOp)

def event : Op → List Change
  | .vector s v => if s="cur" then [.cur v] else if s="rows" then [.row v] else []
  | _ => []

def ins : TraceFinal.Instr → List Change
  | .note e => event e
  | .store _ => []

def strip {α : Type} (f : α → List Change) (xs : List α) := xs.flatMap f
abbrev tape := strip event

theorem strip_nil {α : Type} (f : α → List Change) : strip f []=[] := rfl
#print axioms strip_nil
theorem strip_cons {α : Type} (f : α → List Change) (x : α) (xs : List α) :
    strip f (x::xs)=f x++strip f xs := rfl
#print axioms strip_cons
theorem strip_app {α : Type} (f : α → List Change) (xs ys : List α) :
    strip f (xs++ys)=strip f xs++strip f ys := List.flatMap_append
#print axioms strip_app
theorem strip_ite {α : Type} (f : α → List Change) (p : Prop) [Decidable p] (x y : List α) :
    strip f (if p then x else y)=if p then strip f x else strip f y := by split <;> rfl
#print axioms strip_ite
theorem strip_many {α β : Type} (f : β → List Change) (g : α → List β) (l : List α) :
    strip f (l.flatMap g)=strip (fun x => strip f (g x)) l := by
  induction l <;> simp only [List.flatMap_cons,List.flatMap_nil,strip_cons,strip_app,strip_nil, *]
#print axioms strip_many
theorem strip_void {α : Type} (l : List α) : strip (fun _ => []) l=[] := by
  induction l <;> simp only [strip_nil,strip_cons,List.nil_append, *]
#print axioms strip_void
theorem strip_notes (es : Log) : strip ins (notes es)=strip event es := by
  induction es <;> simp_all only [notes,List.map_cons,List.map_nil,strip_cons,strip_nil,ins]
#print axioms strip_notes

def change (s : TraceFinal.Caps) : Change → TraceFinal.Caps
  | .cur v => {s with cur := applyVec s.cur v}
  | .row v => {s with rows := applyVec s.rows v}

theorem replay_tape (es : Log) (s : TraceFinal.Caps) :
    replayCapacity es s=(tape es).foldl change s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change replayCapacity es (capacity s e)=_
    rw [ih,tape,strip_cons,List.foldl_append]
    have h : (event e).foldl change s=capacity s e := by
      cases e <;> try rfl
      simp only [event,capacity]
      split <;> first | rfl | split <;> rfl
    rw [h]
#print axioms replay_tape

macro "sweep_tape" : tactic => `(tactic|
  simp only [strip_notes,strip_app,strip_ite,strip_cons,strip_nil,strip_many,
    strip_void,ins,event,probeLB,List.nil_append,List.append_nil,ite_self,
    String.reduceAppend, String.reduceEq, if_true, if_false, Bool.false_eq_true])

theorem issue_tape (M : Nat) (xs : Code) (v : Nat → Nat) :
    strip event (issue M xs v).1=strip ins xs := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [issue,pre,strip_app,strip_cons,strip_nil,ih,ins,event,
      List.nil_append,List.append_nil]
#print axioms issue_tape

theorem offer_tape (M H B : Nat) (x : Item) : strip ins (offer M H B x)=[] := by
  unfold offer
  sweep_tape
#print axioms offer_tape

theorem loop_tape {α : Type} (tag : String) (test : α → TraceFinal.Run Bool) (body : α → Code)
    (xs : List α) (ht : ∀ x, strip event (test x).1=[]) (hb : ∀ x, strip ins (body x)=[]) :
    strip ins (loop tag test body xs)=[] := by
  induction xs <;> simp only [loop,strip_app,strip_notes,strip_cons,strip_nil,event,ht,hb,
    strip_ite,List.nil_append,ite_self, *]
#print axioms loop_tape

theorem gate_tape (a : ForwardTables) (j B : Nat) (x : Item) :
    strip event (gate a j B x).1=[] := by unfold gate; split <;> rfl
#print axioms gate_tape

theorem grid_tape (d : Grid) (a : ForwardTables) (M B : Nat) (es q : Log)
    (he : strip event es=[]) (hq : strip event q=[]) :
    strip ins (grid d a M B es q)=[] := by
  have h : strip ins (loop "a<len(A)" (outer d M B) (fun k =>
      loop "l<len(L)" (inner d a M B k) (fun l =>
        notes es ++ offer M (a.count holes 1) B (d.item k l)) d.ls) d.as)=[] := by
    apply loop_tape
    · intro k; unfold outer; split <;> rfl
    intro k
    apply loop_tape
    · intro l
      unfold inner
      split
      · dsimp only
        split
        · simp only [pre,strip_app,gate_tape,List.append_nil]; rfl
        · rfl
      · rfl
    · intro l; rw [strip_app,strip_notes,he,offer_tape]; rfl
  unfold grid
  simp only [strip_app,strip_ite,strip_notes,h,he,hq,prefixOps]
  sweep_tape
#print axioms grid_tape
end P2775Temporal.Scan.FinalIntegration
