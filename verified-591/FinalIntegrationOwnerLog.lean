import FinalIntegrationVectorDebit
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Hidden events carry the vector identity (true for rows).
abbrev Detailed := List (Op ⊕ (Bool × Micro))
def hidden (row : Bool) (xs : List Micro) : Detailed := xs.map fun m => .inr (row,m)
def visible : Op ⊕ (Bool × Micro) → Option Op
  | .inl op => some op
  | .inr _ => none
def elementWork : Op ⊕ (Bool × Micro) → Nat
  | .inl _ => 0
  | .inr (r,m) => (if r then 22 else 5)*microCost m
def elementSum (l : Detailed) := (l.map elementWork).sum

def detail (s : TraceFinal.Caps) : List Change → Detailed
  | [] => []
  | e::es => hidden (match e with | .row _ => true | .cur _ => false) (effects s e) ++
      detail (change s e) es

def expandA (s : TraceFinal.Caps) : Log → Detailed
  | [] => []
  | op::es => .inl op :: (detail s (event op) ++ expandA (capacity s op) es)

def shutdown (s : TraceFinal.Caps) :=
  hidden false (micro s.cur .drop) ++ hidden true (micro s.rows .drop)

def decorated (es : Log) (v : Int) (out : String) :=
  let s := fresh (0,0) 0
  expandA s es ++ shutdown (replayCapacity es s) ++ [.inl (.output v out)]

theorem hidden_eq (r : Bool) (xs : List Micro) :
    (hidden r xs).filterMap visible=[] ∧
    elementSum (hidden r xs)=(if r then 22 else 5)*consumed xs := by
  induction xs with
  | nil => simp [hidden,elementSum,consumed]
  | cons x xs ih =>
    simp only [hidden,List.map_cons,List.filterMap_cons,visible,elementSum,List.sum_cons,elementWork,
      consumed,Nat.mul_add] at ih ⊢
    exact ⟨ih.1,by rw [ih.2]⟩
#print axioms hidden_eq

theorem detail_eq (s : TraceFinal.Caps) (l : List Change) :
    (detail s l).filterMap visible=[] ∧ elementSum (detail s l)=spend s l := by
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have e := ih (change s x)
    cases x <;> rw [detail,List.filterMap_append,(hidden_eq ..).1,e.1]
    all_goals refine ⟨rfl,?_⟩
    all_goals rw [elementSum,List.map_append,sum_append,← elementSum,← elementSum,(hidden_eq ..).2,e.2]
    all_goals rfl
#print axioms detail_eq

theorem expandA_eq (s : TraceFinal.Caps) (es : Log) :
    (expandA s es).filterMap visible=es ∧ elementSum (expandA s es)=spend s (tape es) := by
  induction es generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have eq : (event x).foldl change s=capacity s x := by
      have h := (replay_tape [x] s).symm
      rw [tape,strip_cons,strip_nil,List.append_nil] at h
      exact h
    rw [expandA]
    constructor
    · simp only [List.filterMap_cons,visible,List.filterMap_append,(detail_eq ..).1,
        (ih (capacity s x)).1,List.nil_append]
    · rw [elementSum,List.map_cons,List.sum_cons,elementWork,Nat.zero_add,List.map_append,
        sum_append,← elementSum,← elementSum,(detail_eq ..).2,(ih _).2,tape,strip_cons,spend_append,eq]
#print axioms expandA_eq

theorem expandA_cut (s : TraceFinal.Caps) (x y : Log) :
    expandA s (x++y)=expandA s x++expandA (replayCapacity x s) y := by
  induction x generalizing s with
  | nil => rfl
  | cons e x ih =>
    change expandA s (e::(x++y))=expandA s (e::x)++expandA (replayCapacity x (capacity s e)) y
    rw [expandA,expandA,ih,List.cons_append,List.append_assoc]
#print axioms expandA_cut

theorem shutdown_eq (s : TraceFinal.Caps) (c : s.cur.size=0) (r : s.rows.size=0) :
    (shutdown s).filterMap visible=[] ∧ elementSum (shutdown s)=0 ∧
    Life s.cur.cap (arena s.cur) (micro s.cur .drop) ⟨0,0,0,0⟩ ∧
    Life s.rows.cap (arena s.rows) (micro s.rows .drop) ⟨0,0,0,0⟩ := by
  refine ⟨by simp [shutdown,(hidden_eq ..).1],?_,drop_steps _ (by omega),drop_steps _ (by omega)⟩
  rw [shutdown,elementSum,List.map_append,sum_append,← elementSum,← elementSum,
    (hidden_eq ..).2,(hidden_eq ..).2]
  simp [micro,c,r,retire,consumed,microCost]
#print axioms shutdown_eq

theorem decorated_eq (es : Log) (v : Int) (out : String)
    (c : (replayCapacity es (fresh (0,0) 0)).cur.size=0)
    (r : (replayCapacity es (fresh (0,0) 0)).rows.size=0) :
    (decorated es v out).filterMap visible=es++[.output v out] ∧
    elementSum (decorated es v out)=spend (fresh (0,0) 0) (tape es) := by
  have sh := shutdown_eq _ c r
  simp only [decorated,List.filterMap_append,sh.1,(expandA_eq ..).1,List.append_nil]
  refine ⟨rfl,?_⟩
  rw [elementSum,List.map_append,List.map_append,sum_append,sum_append,
    ← elementSum,← elementSum,(expandA_eq ..).2,sh.2.1]
  simp [elementWork]
#print axioms decorated_eq

theorem annotated_cut {j : Job T W} {es : Log}
    (h : Script 0 (tape es) (batches j) (trims j))
    (x y : Log) (op : Op) (e : Change) (cut : es=x++op::y) (one : event op=[e]) :
    let s := fresh (0,0) 0
    let p := replayCapacity x s
    OwnerPoint j p e ∧
    expandA s es=expandA s x++(.inl op::(detail p [e]++expandA (change p e) y)) := by
  intro s p
  subst es
  have a := all_cuts (j:=j) (x:=x) (y:=op::y) h
  simp only [AtCut,tape,strip_cons,one,List.cons_append,List.nil_append] at a
  have q : capacity p op=change p e := by
    have t := replay_tape [op] p
    simp only [tape,strip_cons,one,strip_nil,List.append_nil] at t
    exact t
  refine ⟨owner_point a,?_⟩
  rw [expandA_cut,expandA,one]
  change _++(.inl op::(detail p [e]++expandA (capacity p op) y))=_
  rw [q]
#print axioms annotated_cut

end P2775Temporal.Scan.FinalIntegration
