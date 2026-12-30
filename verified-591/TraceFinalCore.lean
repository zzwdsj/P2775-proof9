import UnifiedCppHistory
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

abbrev Item := EntryState × Nat
inductive VecOp where
  | make (n : Nat)
  | push (n : Nat)
  | clear (old : Nat)
  | reserveIf (requested : Nat)
  | resize (n : Nat)
  | sort (n : Nat)
  | drop
inductive Op where
  | calc (site : String) (values : List Int)
  | test (site : String) (outcome : Bool)
  | vector (site : String) (op : VecOp)
  | lower (cells : List (LBCell × Nat))
  | read (site : String) (i val : Nat)
  | write (site : String) (i val : Nat)
  | key (scope : Invocation) (bit : Bool) (occ free : List Nat) (fresh : Bool)
  | pair (r z : Pay)
  | ticket (x : Ticket)
  | sort (site : String) (before after : List Nat)
  | arg (site : String) (x : Item)
  | whereRead (id : Nat) (pos : Option Nat)
  | whereWrite (id : Nat) (pos : Option Nat)
  | add (row k : Nat) (before : Row) (x : Label) (after : Option Row)
  | batch (row K H : Nat) (raw : Calls)
  | tryRound (p : Trials) (B : Nat)
  | output (code : Int) (printed : String)

abbrev Log := List Op
abbrev Run (α : Type) := Log × α
def pre {α : Type} (es : Log) (q : Run α) : Run α := (es++q.1,q.2)
def bindRun {α β : Type} (q : Run (Option α)) (f : α → Run (Option β)) : Run (Option β) :=
  match q.2 with
  | none => (q.1,none)
  | some x => pre q.1 (f x)

theorem next_val {α β : Type} (q : Run (Option α)) (f : α → Run (Option β)) :
    (bindRun q f).2=q.2.bind (fun x => (f x).2) := by
  unfold bindRun
  cases q.2 <;> rfl
#print axioms next_val

def probeLB (a : ForwardTables) (j : Nat) (t : EntryState) : Op :=
  .lower ((operands j t).map fun c => (c,c.get a))

def gate (a : ForwardTables) (j B : Nat) (x : Item) : Run Bool :=
  if B<infCost then
    let v := x.2+a.read j x.1
    ([.test "budget<INF" true,probeLB a j x.1,.calc "val+lower" [x.2,a.read j x.1,v],
      .test ">budget" (decide (v>B))],decide (v≤B))
  else ([.test "budget<INF" false],true)

theorem gate_val (a : ForwardTables) (j B : Nat) (x : Item) :
    (gate a j B x).2=atGuard a j B x := by
  unfold gate atGuard
  split <;> rfl
#print axioms gate_val

theorem gate_read {a : ForwardTables} {j n : Nat} {rs : List Layer}
    (u : Located a n (j+1) rs) (x : Item) (col : CppColumns n x.1) (B : Nat) :
    (∀ c∈gateCells B j x.1, c.valid a) ∧
    ((gateCells B j x.1).map (LBCell.get a)).sum=(if B<infCost then a.read j x.1 else 0) ∧
    (gate a j B x).2=cppGuard B rs x := by
  obtain ⟨v,e⟩ := u.operands_ok col
  rw [gate_val,u.guard B x col,(u.at_row _ col).2]
  by_cases h : B<infCost <;> simp [gateCells,h,e]
  exact v
#print axioms gate_read

def accLog (site : String) (push : Bool) : List Nat → Nat → Nat → Nat → Log
  | [],i,_,_ => [.test (site++".loop") false]
  | x::xs,i,v,n =>
    [.test (site++".loop") true,.read site i x,.calc "+=" [v,x,v+x]] ++
    (if push then [.read site i x,.vector "adjust.v" (.push n)] else []) ++
    accLog site push xs (i+1) (v+x) (n+1)

def sumFrom : List Nat → Nat → Nat
  | [],v => v
  | x::xs,v => sumFrom xs (v+x)

theorem sum_eq (l : List Nat) (v : Nat) : sumFrom l v=v+l.sum := by
  induction l generalizing v with
  | nil => simp [sumFrom]
  | cons x xs ih => rw [sumFrom,ih,List.sum_cons,Nat.add_assoc]
#print axioms sum_eq

def prefixOps (name : String) (l : List Nat) : Log :=
  [.vector (name++".copy") (.make l.length),.sort name l (ordered l),
    .vector name (.make 1)] ++
  (List.range l.length).flatMap (fun i =>
    let v := (cppPrefix l)[i]?.getD 0
    let x := (ordered l)[i]?.getD 0
    [.calc "p.back()+x" [v,x,v+x],.vector name (.push (i+1))]) ++
  [.test (name++".loop") false,.vector (name++".copy") .drop]

-- Pending stores are instructions. Their old value is read only by the interpreter.
inductive Instr where
  | note (e : Op)
  | store (x : Item)
abbrev Code := List Instr
def notes (es : Log) : Code := es.map Instr.note
def commits (c : Code) : Calls := c.filterMap fun
  | .note _ => none
  | .store x => some x

theorem notes_nil (l : Log) : commits (notes l)=[] := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact ih
#print axioms notes_nil

theorem commits_app (p q : Code) : commits (p++q)=commits p++commits q := by
  exact List.filterMap_append
#print axioms commits_app

theorem commits_many {α : Type} (l : List α) (f : α → Code) :
    commits (l.flatMap f)=l.flatMap fun x => commits (f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,commits_app,ih]
#print axioms commits_many

def issue (M : Nat) : Code → (Nat → Nat) → Run (Nat → Nat)
  | [],a => ([],a)
  | .note e::xs,a => pre [e] (issue M xs a)
  | .store x::xs,a =>
    let i := initId M x.1
    let z := min (a i) x.2
    pre [.read "init" i (a i),.write "init" i z] (issue M xs (putEntry M a x))

theorem issue_val (M : Nat) (c : Code) (a : Nat → Nat) :
    (issue M c a).2=(commits c).foldl (putEntry M) a := by
  induction c generalizing a with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | note o => exact ih a
    | store x => exact ih (putEntry M a x)
#print axioms issue_val

def sweep (M : Nat) (v : Nat → Nat) : List EntryState → Nat → Run Calls
  | [],_ => ([.test "j<6" false],[])
  | t::ts,n =>
    let i := initId M t
    let z := v i
    let es : Log := [.read "init" i z,.test "val<INF" (decide (z<infCost))]
    if z<infCost then
      let q := sweep M v ts (n+1)
      (es++[.arg "cur" (t,z),.vector "cur" (.push n)]++q.1,(t,z)::q.2)
    else pre es (sweep M v ts n)

theorem sweep_val (M : Nat) (v : Nat → Nat) (ts : List EntryState) (n : Nat) :
    (sweep M v ts n).2=((ts.filter fun t => v (initId M t)<infCost).map fun t =>
      (t,v (initId M t))) := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : v (initId M t)<infCost <;> simp [sweep,pre,h,ih]
#print axioms sweep_val

theorem decode_read (M j a l : Nat) :
    initId M (decode j a l)=(j*M+a)*M+l := by
  have tag : 2*(-(decode j a l).b).toNat+(decode j a l).need.toNat=j := by
    by_cases h : j%2=1 <;> simp [decode,h] <;> omega
  rw [initId,tag]; rfl
#print axioms decode_read

end P2775Temporal.Scan.TraceFinal
