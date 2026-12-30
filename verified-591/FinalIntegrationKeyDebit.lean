import FinalIntegrationBindPaths
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Three-way lexicographic tuple comparison. A length/end test is one
-- inspection, as in Phys.inspected. An unequal prefix stops the scan.
def lexRead : List Nat → List Nat → Ordering × Nat
  | [],[] => (.eq,1)
  | [],_::_ => (.lt,1)
  | _::_,[] => (.gt,1)
  | x::xs,y::ys => if x=y then ((lexRead xs ys).1,1+(lexRead xs ys).2)
      else (if x<y then .lt else .gt,1)

theorem lex_read (l r : List Nat) :
    ((lexRead l r).1=.eq ↔ l=r) ∧ (lexRead l r).2=inspected l r := by
  induction l generalizing r with
  | nil => cases r <;> simp [lexRead,inspected]
  | cons x xs ih =>
    cases r with
    | nil => simp [lexRead,inspected]
    | cons y ys =>
      by_cases h : x=y
      · simp [lexRead,h,ih,inspected]
      · by_cases p : x<y <;> simp [lexRead,h,p,inspected]
#print axioms lex_read

def tupleRead (x y : Vectors) : Ordering × Nat :=
  if x.bit=y.bit then
    let a := lexRead x.yo y.yo
    if a.1=.eq then
      let b := lexRead x.yf y.yf
      (b.1,1+a.2+b.2)
    else (a.1,1+a.2)
  else (if x.bit then .gt else .lt,1)

theorem tuple_read (x y : Vectors) :
    ((tupleRead x y).1=.eq ↔ (x.bit,x.yo,x.yf)=(y.bit,y.yo,y.yf)) ∧
    (tupleRead x y).2≤1+inspected x.yo y.yo+inspected x.yf y.yf := by
  unfold tupleRead
  by_cases e : x.bit=y.bit
  · by_cases h : x.yo=y.yo
    · simp [e,(lex_read ..).1,h,(lex_read ..).2]
    · simp [e,(lex_read ..).1,h,(lex_read ..).2]
  · rw [if_neg e]
    split <;> simp [e] <;> omega
#print axioms tuple_read

def readCost (x : Vectors) (vs : List Vectors) :=
  2*(x.yo.length+x.yf.length)+(vs.map fun v => (tupleRead x v).2).sum

theorem read_cost (x : Vectors) (vs : List Vectors) : readCost x vs≤keyEvents x vs := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    simp only [readCost,keyEvents,List.map_cons,List.sum_cons] at ih ⊢
    have := (tuple_read x v).2
    omega
#print axioms read_cost

def executedKeys (j : Job T W) (a : ForwardTables) (refs : References j) :=
  ((actualSeeds j a).map fun z => readCost (seedVectors j z) (bindPath j a refs z)).sum

def unusedKeys (j : Job T W) (a : ForwardTables) (refs : References j) :=
  let test := probeGuard T W.robot W.holes
  let x := fun z => seedVectors j z
  let p := bindPath j a refs
  ((j.adj.seeds W.robot).map fun z => if test z then keyEvents (x z) (p z)-readCost (x z) (p z)
    else 2*((x z).yo.length+(x z).yf.length)).sum

theorem no_probe (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (refs : References j) {z : Seed} (skip : probeGuard T W.robot W.holes z=false) :
    bindPath j a refs z=[] := by
  have eq : (traceKeys j a).filterMap (selected true)=actualSeeds j a :=
    (dispatch_eq j (fun _ => []) [] _).2.1
  have ne : z∉(traceKeys j a).filterMap (selected true) := by
    rw [eq,raw_eq j u]
    intro m
    have := (List.mem_filter.mp m).2
    simp [skip] at this
  unfold bindPath
  rw [lookup_missing _ _ ne]
#print axioms no_probe

theorem key_debit (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (refs : References j) :
    executedKeys j a refs+unusedKeys j a refs=keyTotal j (bindPath j a refs) := by
  simp only [executedKeys,unusedKeys,keyTotal,raw_eq j u]
  induction j.adj.seeds W.robot with
  | nil => rfl
  | cons z zs ih =>
    cases h : probeGuard T W.robot W.holes z
    · simp only [List.filter_cons,h,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons,
        no_probe j u refs h]
      have q (x : Vectors) : keyEvents x []=2*(x.yo.length+x.yf.length) := by simp [keyEvents]
      rw [q]; omega
    · simp only [List.filter_cons,h,if_true,List.map_cons,List.sum_cons]
      have := read_cost (seedVectors j z) (bindPath j a refs z)
      omega
#print axioms key_debit

theorem issue_split (M : Nat) (p q : Code) (v : Nat → Nat) :
    issue M (p++q) v=pre (issue M p v).1 (issue M q (issue M p v).2) := by
  induction p generalizing v with
  | nil => simp [pre,issue]
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,issue,ih,pre,List.append_assoc]
#print axioms issue_split

def keyOp (j : Job T W) (z : Seed) (b : Bool) :=
  let x := seedVectors j z
  Op.key (invocation z) x.bit x.yo x.yf b

def codeBefore (j : Job T W) (a : ForwardTables) (B M : Nat) (pre : List Event) (z : Seed) :=
  let base := j.adj.sideDepths W.holes W.robot ++ [0]
  direct base M (a.count holes 1) B ++
    pre.flatMap (compile j (atSeed j.adj W.robot W.holes a M B)) ++
    notes (collectRoots j.adj W.holes "inner" (tip z) none)

theorem entry_key (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) {p q : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a=p++.emplace z b::q) :
    let M := min ((j.adj.sideDepths W.holes W.robot).length+1+2) (a.count targets 1)+1
    let before := (issue M (codeBefore j a B M p z) (fun _ => infCost)).1
    ∃ head tail, head.length=4 ∧ (entries j.adj W.robot W.holes a B).1=
      head++before++keyOp j z b::tail := by
  intro M before
  let f := atSeed j.adj W.robot W.holes a M B
  have h := (dispatched j u M B).1
  rw [cut,List.flatMap_append,List.flatMap_cons] at h
  have key : ∃ after, direct (j.adj.sideDepths W.holes W.robot++[0]) M (a.count holes 1) B ++
      dispatch j.adj W.robot W.holes f [] (TraceFinal.stages j.adj W.robot W.holes a)=
      codeBefore j a B M p z ++ TraceFinal.Instr.note (keyOp j z b)::after := by
    unfold f
    rw [← h]
    simp only [compile,codeBefore,notes,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append,keyOp]
    exact ⟨_,rfl⟩
  obtain ⟨after,e⟩ := key
  unfold entries
  dsimp only
  unfold f M at e
  rw [e,issue_split]
  simp only [issue,pre,List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨[_,_,_,_],_,rfl,rfl⟩
#print axioms entry_key

end P2775Temporal.Scan.FinalIntegration
