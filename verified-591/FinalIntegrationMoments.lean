import FinalIntegrationPassCapacity
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def loading (c : Carry) (old i : Nat) : TraceFinal.Caps :=
  ⟨(c.atSize old).cur,((c.atSize old).rows.batch i)⟩

def sending (c : Carry) (b : Phys.Batch) (k : Nat) : TraceFinal.Caps :=
  ⟨(Vec.mk 0 (max c.cap.2 b.1) c.moved.2).batch k,(loading c 0 b.1).rows⟩

-- The event, its index, and the entire state just before the operation.
inductive Moment (c : Carry) (b : Phys.Batch) : TraceFinal.Caps → Change → Prop where
  | load (old i : Nat) : old≤c.cap.2 → i<b.1 →
      Moment c b (loading c old i) (.row (.push i))
  | reset (old : Nat) : old≤c.cap.2 →
      Moment c b (loading c old b.1) (.cur (.clear old))
  | reserve : Moment c b (loading c 0 b.1) (.cur (.reserveIf b.1))
  | send (k : Nat) : k<b.2 → Moment c b (sending c b k) (.cur (.push k))
  | empty : Moment c b (sending c b b.2) (.row (.clear b.1))
  | trim (k : Nat) : k≤b.2 →
      Moment c b ((carryStep c b).atSize b.2) (.cur (.resize k))

def prior (l : List Phys.Batch) := l.foldl carryStep initialCarry

inductive Point (j : Job T W) : TraceFinal.Caps → Change → Prop where
  | during {s e} (l r : List Phys.Batch) (b : Phys.Batch) :
      batches j=l++b::r → Moment (prior l) b s e → Point j s e
  | last (l r : List Phys.Batch) (old : Nat) : batches j=l++r → old≤(prior l).cap.2 →
      Point j ((prior l).atSize old) (.cur (.clear old))

def Along (P : TraceFinal.Caps → Change → Prop) (s : TraceFinal.Caps) (l : List Change) :=
  ∀ x e y, l=x++e::y → P (x.foldl change s) e

theorem along_app {P : TraceFinal.Caps → Change → Prop} {s : TraceFinal.Caps}
    {l r : List Change} (h : Along P s l) (g : Along P (l.foldl change s) r) :
    Along P s (l++r) := by
  intro x e y eq
  rcases List.append_eq_append_iff.mp eq with ⟨w,u,v⟩|⟨w,u,v⟩
  · subst x
    rw [List.foldl_append]
    exact g w _ _ v
  · subst l
    cases w with
    | nil =>
      rw [List.append_nil] at g
      exact g [] e y v.symm
    | cons d w =>
      obtain ⟨rfl,_⟩ := List.cons.inj v
      exact h x _ w rfl
#print axioms along_app

theorem along_one {P : TraceFinal.Caps → Change → Prop} {s : TraceFinal.Caps} {e : Change}
    (h : P s e) : Along P s [e] := by
  rintro (_|⟨x,xs⟩) d y eq
  · cases eq; exact h
  · have := congrArg List.length eq
    simp at this
#print axioms along_one

theorem along_push {P : TraceFinal.Caps → Change → Prop} {s : TraceFinal.Caps}
    (f : VecOp → Change) (n : Nat)
    (h : ∀ i, i<n → P ((pushes f 0 i).foldl change s) (f (.push i))) :
    Along P s (pushes f 0 n) := by
  induction n with
  | zero => intro x e y eq; cases x <;> contradiction
  | succ n ih =>
    rw [push_join,Nat.zero_add]
    exact along_app (ih fun i hi => h i (by omega)) (along_one (h n (by omega)))
#print axioms along_push

theorem along_flush {j : Job T W} {l r : List Phys.Batch} {b : Phys.Batch}
    (eq : batches j=l++b::r) (old : Nat) (bound : old≤(prior l).cap.2) :
    Along (Point j) ((prior l).atSize old) (flushing old b) := by
  unfold flushing
  apply along_app
  · apply along_app
    · apply along_app
      · apply along_push
        intro i hi
        rw [push_row]
        exact .during l r b eq (.load old i bound hi)
      · rw [push_row]
        exact along_app (l:=[.cur (.clear old)]) (r:=[.cur (.reserveIf b.1)])
          (along_one (.during l r b eq (.reset old bound)))
          (along_one (.during l r b eq .reserve))
    · apply along_push
      intro i hi
      rw [push_cur,List.foldl_append,push_row]
      exact .during l r b eq (.send i hi)
  · rw [List.foldl_append,push_cur,List.foldl_append,push_row]
    exact along_one (.during l r b eq .empty)
#print axioms along_flush
end P2775Temporal.Scan.FinalIntegration
