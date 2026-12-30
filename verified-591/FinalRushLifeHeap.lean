import DotRushCombined
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- A finite run includes both boundary states. Its bound is checked at
-- every step, including a partially copied or partly destroyed buffer.
inductive Run {S E : Type} (step : S → E → S → Prop) (ok : S → Prop) :
    S → List E → S → Prop where
  | nil {x} : ok x → Run step ok x [] x
  | cons {x y z e l} : ok x → step x e y → Run step ok y l z → Run step ok x (e::l) z

variable {S E : Type} {R : S → E → S → Prop} {P : S → Prop}
theorem Run.start {x y l} (h : Run R P x l y) : P x := by
  cases h <;> assumption
#print axioms Run.start

theorem Run.cat {x y z l r} (h : Run R P x l y) (g : Run R P y r z) : Run R P x (l++r) z := by
  induction h with
  | nil => exact g
  | cons f a _ ih => exact .cons f a (ih g)
#print axioms Run.cat

theorem Run.split {x y l} (h : Run R P x l y) (p q) (e : l=p++q) :
    ∃ m, Run R P x p m ∧ P m ∧ Run R P m q y := by
  subst l
  induction p generalizing x with
  | nil => exact ⟨x,.nil h.start,h.start,h⟩
  | cons _ _ ih =>
    cases h with
    | cons f a t =>
      obtain ⟨m,u,v,w⟩ := ih t
      exact ⟨m,.cons f a u,v,w⟩
#print axioms Run.split

abbrev Mem := List (Name × Arena)
def liftH (h : Heap) : Mem := h.map fun x => (x.1,arena x.2)
def size (h : Mem) := (h.map fun x => x.2.cap+x.2.next).sum
def bound (k : Nat) (h : Mem) := size h≤k

theorem baseSize_eq (h : Heap) : size (liftH h)=used h := by
  simp [size,liftH,arena,used,Function.comp_def]
#print axioms baseSize_eq

inductive Atom where
  | beginObj (x : Name) (n : Nat)
  | cell (x : Name) (m : Micro)
  | finish (x : Name)
  | move (x y : Name)
  | sort (x : Name) (n : Nat)
  | bump (n : Nat)
  | shift (n : Nat)
  | test (n : Nat)

def atoms : Act → List Atom
  | .make x n => [.beginObj x n]
  | .append x v n => (appendTape v n).map (.cell x)
  | .drop x v => (releaseTape v).map (.cell x) ++ [.finish x]
  | .give x y => [.move x y]
  | .sort x n => [.sort x n]
  | .bump n => [.bump n]
  | .shift n => [.shift n]
  | .test n => [.test n]

def slot (p : Mem) (x : Name) (v : Arena) (s : Mem) : Mem := p++(x,v)::s
inductive Step (k : Nat) : Mem → Atom → Mem → Prop where
  | new (s x n) : Step k s (.beginObj x n) ((x,arena (bulk n))::s)
  | cell (p x s a b e) : microStep a e=some b →
      Step k (slot p x a s) (.cell x e) (slot p x b s)
  | endObj (p x s) : Step k (slot p x ⟨0,0,0,0⟩ s) (.finish x) (p++s)
  | move (s x y v) : Step k ((x,v)::s) (.move x y) ((y,v)::s)
  | sort (p x s v) : size (slot p x v s)+v.used+1≤k →
      Step k (slot p x v s) (.sort x v.used) (slot p x v s)
  | bump (s v) : Step k ((.yy,v)::s) (.bump v.used) ((.yy,v)::s)
  | shift (s v) : Step k ((.yy,v)::s) (.shift (v.used-1)) ((.yy,v)::s)
  | test (s n) : Step k s (.test n) s

abbrev ReplayH (k : Nat) := Run (Step k) (bound k)

theorem slot_size (p s : Heap) (x : Name) (v : Arena) :
    size (slot (liftH p) x v (liftH s))=used p+(v.cap+v.next+used s) := by
  simp [slot,size,liftH,arena,used,Function.comp_def,sum_append]
#print axioms slot_size

theorem focus_life (p s : Heap) (x : Name) {k c a b l}
    (h : Life c a l b) (le : used p+used s+c≤k) :
    ReplayH k (slot (liftH p) x a (liftH s)) (l.map (.cell x)) (slot (liftH p) x b (liftH s)) := by
  have ok (v : Arena) (g : Fits v c) : bound k (slot (liftH p) x v (liftH s)) := by
    rw [bound,slot_size]
    have := g.2.2
    omega
  induction h with
  | nil f => exact .nil (ok _ f)
  | step f e _ ih => exact .cons (ok _ f) (.cell _ _ _ _ _ _ e) ih
#print axioms focus_life

theorem replay_act {k h a t} (r : Own k h a t) (last : bound k (liftH t)) :
    ReplayH k (liftH h) (atoms a) (liftH t) := by
  cases r with
  | grow x v n c le life =>
    exact focus_life [] _ x life (by simpa [used] using le)
  | below x v y w n c le _ life =>
    apply focus_life [(y,w)] _ x life
    simp only [used,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at *
    omega
  | drop x v le life =>
    apply (focus_life [] _ x life ?_).cat
    · exact .cons (by simp [bound,slot_size,used] at *; omega) (.endObj _ _ _) (.nil last)
    · simp only [used,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at *
      omega
  | popArg x v w le life =>
    apply (focus_life [(x,v)] _ .param life ?_).cat
    · refine .cons ?_ (.endObj _ _ _) (.nil last)
      rw [bound,slot_size]
      simp only [used,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at *
      omega
    · simp only [used,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at *
      omega
  | make x n le => exact .cons (by rw [bound,baseSize_eq]; omega) (.new _ _ _) (.nil last)
  | give x y v le => exact .cons (by rw [bound,baseSize_eq]; exact le) (.move _ _ _ _) (.nil last)
  | sort x v le =>
    refine .cons last (.sort [] x _ (arena v) ?_) (.nil last)
    simpa [size,slot,used,arena,Function.comp_def] using le
  | bump => exact .cons last (.bump _ _) (.nil last)
  | shift => exact .cons last (.shift _ _) (.nil last)
  | test => exact .cons last (.test _ _) (.nil last)
#print axioms replay_act

theorem micro_scope {k h t l} (r : Scope k h l t) :
    ReplayH k (liftH h) (l.flatMap atoms) (liftH t) := by
  induction r with
  | nil h => exact .nil (by rw [bound,baseSize_eq]; exact h)
  | step o _ ih => exact (replay_act o ih.start).cat ih
#print axioms micro_scope

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
