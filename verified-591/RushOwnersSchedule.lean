import RushOwnersEntry
namespace P2775Temporal.Scan.FinalIntegration.RushOwners
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- A statement carries the old explicit observations and a separate owner tag.
-- The entry tag stores the actual interleaving, including implicit releases.
inductive Tag where
  | plain
  | graphRow (u k : Nat)
  | pathStep (e : Option Tick)
  | install (x : Name) (k : Nat)
  | bucket (i : Nat) (l : List Mark)
  | assign (x : Name) (n D : Nat)
  | entry (d : StageData) (openOps : List Act) (body : List Piece) (closeOps : List Act)
  | front (v : Part) (ops : List Act)
  | construct (x : Name)
  | destroy (x : Name)
  | dpStart
  | dpExit

abbrev Statement := Tag × Log
def erase (xs : List Statement) := xs.flatMap Prod.snd

theorem erase_append (xs ys : List Statement) :
    erase (xs++ys)=erase xs++erase ys := List.flatMap_append
#print axioms erase_append

def frontBlock (a : ForwardTables) (n : Nat) (v : Part) : Statement :=
  (.front v (frontActs n v),expand a zeroed n (a.count targets 1) (a.count holes 1) v)

def pass (j : Job T W) (a : ForwardTables) (d : StageData) : List Statement :=
  let r := j.attempt d.1 d.2
  let M := entryWidth j a
  let k := baseSize j
  [(.plain,[.tryRound d.1 d.2]),
   (.entry d (entryOpen M k) (rear j a d.2) (entryClose M k),entryLog j a d.2)] ++
  (segments j a d).map (frontBlock a T.vertices.length) ++
  [(.plain,if bestCost r.2<infCost ∨ r.1=infCost then exits r else exits r++retryOps T.vertices.length r.1)]

def passes (j : Job T W) (a : ForwardTables) :=
  (order j a zeroed).flatMap (pass j a)

def entryTag : Statement → List (StageData × List Piece)
  | (.entry d _ l _,_) => [(d,l)]
  | _ => []

theorem passes_exact (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    erase (passes j a)=(driver j a zeroed).1 ∧
    (passes j a).flatMap entryTag=(order j a zeroed).map (fun d => (d,rear j a d.2)) := by
  have zero (l : List Part) :
      (l.map (frontBlock a T.vertices.length)).flatMap entryTag=[] := by
    induction l with
    | nil => rfl
    | cons _ _ h => exact h
  constructor
  · rw [passes,order,(driver_cut j u zeroed).2,(driver_cut j u zeroed).1]
    unfold erase flattenRounds chunks
    rw [List.flatMap_assoc,List.flatMap_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro d md
    simp only [pass,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.flatMap_map,
      Function.comp_def,frontBlock,entry_erases j u,(pass_projection j u zeroed md).1,
      List.cons_append,List.nil_append,List.append_nil,List.append_assoc]
  · unfold passes
    induction order j a zeroed with
    | nil => rfl
    | cons d l ih =>
      rw [List.flatMap_cons,List.flatMap_append,ih,List.map_cons]
      simp only [pass,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,entryTag,zero,
        List.append_nil,List.nil_append,List.singleton_append]
#print axioms passes_exact

def setupBody (j : Job T W) (a : ForwardTables) : List Statement :=
  let K := a.count targets 1
  let H := a.count holes 1
  [(.install .side (a.D+1),[.vector "side" (.make (a.D+1))]),
   (.install .tasks (a.D+2),[.vector "tasks" (.make (a.D+2))]),
   (.install .holes (a.D+2),[.vector "holes" (.make (a.D+2))])] ++
  ((List.range (a.D+1)).reverse.map fun i =>
    (Tag.bucket i (sideTrace j a i),(sideTrace j a i).flatMap (markOp W.holes))) ++
  [(.plain,[.read "tasks" 1 K,.read "holes" 1 H,.calc "stride" [K+H+1]]),
   (.install .loc (2*(K+1)*(K+H+1)),[.vector "where" (.make (2*(K+1)*(K+H+1)))]),
   (.plain,[.test "n>=80" (decide (80≤a.n))])] ++
  if 80≤a.n then
    [(.assign .taskLB a.n a.D,[.calc "taskLB.assign" [a.D+1,a.n+1]]),
     (.assign .holeLB a.n a.D,[.calc "holeLB.assign" [a.D+1,a.n+1]]),
     (.plain,(List.range a.D).reverse.flatMap (tableOps a))]
  else []

theorem setup_exact (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t) :
    let a := I.tables (line I W) W.holes
    let j := b.job f ne
    erase (setupBody j a)=setup I (line I W) W.holes ∧
    ∀ i, i≤a.D →
      let xs := BucketTrace W.holes (sideTrace j a i)
      let c := (binsAt j i (fun v => !W.holes v)).length
      let k := (binsAt j i W.holes).length
      Scope (sideStore j i) (routedHeap [] 0 0) (fillActs xs 0 0) (routedHeap [] c k) := by
  intro a j
  have d : a.D=I.tree.dep W.robot := (I.found_line b.start (I.path_spec b.start)).1
  constructor
  · have sides : (List.range (a.D+1)).reverse.flatMap
        (fun i => (sideTrace j a i).flatMap (markOp W.holes))=
        (List.range (a.D+1)).reverse.flatMap (sideOps I (line I W) W.holes) := by
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i h
      have hi := List.mem_range.mp (List.mem_reverse.mp h)
      exact side_ops b f ne i (by omega)
    unfold setupBody erase
    dsimp only
    simp only [List.flatMap_append,List.flatMap_map,Function.comp_def,sides,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc]
    unfold setup
    dsimp only
    unfold a at *
    split <;> simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
      List.cons_append,List.nil_append]
  · intro i hi xs c k
    have h := fill_scope xs [] 0 0 (sideStore j i)
    have e := (side_eq j a i (by omega)).2
    unfold xs at h
    rw [(bucket_rows ..).1,(bucket_rows ..).2,e,e,Nat.zero_add,Nat.zero_add] at h
    exact (h (by unfold sideStore; change 0+_+_≤_; omega)).1
#print axioms setup_exact

def tables : Statement → List Act
  | (.assign x n D,_) => tableAssign x n D
  | _ => []

theorem assign_order (j : Job T W) (a : ForwardTables) :
    (setupBody j a).flatMap tables=
      if 80≤a.n then tableAssign .taskLB a.n a.D ++ tableAssign .holeLB a.n a.D else [] := by
  have h (l : List Nat) : (l.map fun i =>
      (Tag.bucket i (sideTrace j a i),(sideTrace j a i).flatMap (markOp W.holes))).flatMap tables=[] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  unfold setupBody
  dsimp only
  split <;> simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,h,tables,
    List.nil_append,List.append_nil]
#print axioms assign_order

end P2775Temporal.Scan.FinalIntegration.RushOwners
