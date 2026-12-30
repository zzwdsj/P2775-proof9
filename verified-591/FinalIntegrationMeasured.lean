import FinalIntegrationOwnersCover
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Count calls to push/emplace, the reserve guard and taken call,
-- rows.clear and the conditional resize. cur.clear is outside this
-- projection (in particular the terminal clear has no following batch).
def controlUnits (s : TraceFinal.Caps) : Change → Nat
  | .row (.push _) | .cur (.push _) | .row (.clear _) | .cur (.resize _) => 1
  | .cur (.reserveIf k) => 1+(decide (s.cur.cap<k)).toNat
  | _ => 0

def controlSpend (s : TraceFinal.Caps) : List Change → Nat
  | [] => 0
  | e::l => controlUnits s e+controlSpend (change s e) l

theorem control_cat (s : TraceFinal.Caps) (x y : List Change) :
    controlSpend s (x++y)=controlSpend s x+controlSpend (x.foldl change s) y := by
  induction x generalizing s with
  | nil => simp [controlSpend]
  | cons e x ih => rw [List.cons_append,controlSpend,controlSpend,ih,List.foldl_cons,Nat.add_assoc]
#print axioms control_cat

theorem control_push (s : TraceFinal.Caps) (i n : Nat) :
    controlSpend s (pushes .row i n)=n ∧ controlSpend s (pushes .cur i n)=n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [push_join,control_cat,ih,push_single,controlSpend,controlUnits,Nat.add_zero,and_self]
#print axioms control_push

theorem flush_units (s : TraceFinal.Caps) (old : Nat) (b : Phys.Batch) :
    controlSpend s (flushing old b)=b.1+b.2+2+(decide (s.cur.cap<b.1)).toNat := by
  simp only [flushing,control_cat,control_push,controlSpend,controlUnits,List.foldl_append,
    push_row,change,applyVec]
  omega
#print axioms flush_units

theorem scalar_debit {old l bs ts} (run : Script old l bs ts) (s : TraceFinal.Caps) :
    controlSpend s l≤(bs.map scalarBill).sum := by
  induction run generalizing s with
  | nil | clear => exact Nat.le_refl _
  | @beginPass es bs ts n h ih =>
    rw [control_cat,(control_push ..).2,List.map_cons,List.sum_cons,scalarBill]
    have := ih ((pushes .cur 0 n).foldl change s)
    omega
  | @emit es bs ts old b h ih =>
    rw [control_cat,flush_units,List.map_cons,List.sum_cons,scalarBill]
    have := ih ((flushing old b).foldl change s)
    cases decide (s.cur.cap<b.1) <;> simp <;> omega
  | @shrink es bs ts old b k le h ih =>
    rw [control_cat,control_cat,flush_units,List.map_cons,List.sum_cons,scalarBill]
    have := ih ((flushing old b ++ [Change.cur (.resize k)]).foldl change s)
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at this
    simp only [controlSpend,controlUnits]
    cases decide (s.cur.cap<b.1) <;> simp <;> omega
  | @link _ e f _ _ _ _ _ _ h k =>
    rw [control_cat,List.map_append,sum_append]
    exact Nat.add_le_add (h s) (k _)
#print axioms scalar_debit

-- The temporary V(n+1) is a const-reference argument to assign. Its
-- destruction is at the end of each statement, before the next assign.
def tableAssign (id : Name) (n D : Nat) : List Act :=
  [.make .param (n+1),.make id ((D+1)*(n+1)),.drop .param (bulk (n+1))]

def tableActs (n D : Nat) :=
  let r := bulk ((D+1)*(n+1))
  tableAssign .taskLB n D ++ tableAssign .holeLB n D ++
    [Act.drop .holeLB r,.drop .taskLB r]

theorem table_scope (n D : Nat) :
    Scope (2*((D+1)*(n+1))+(n+1)) [] (tableActs n D) [] ∧
    amount (tableActs n D)=4*((D+1)*(n+1))+4*(n+1)+8 := by
  let c := (D+1)*(n+1)
  have g (k : Nat) : Life (bulk k).cap (arena (bulk k)) (releaseTape (bulk k)) ⟨0,0,0,0⟩ :=
    drop_steps _ (Nat.le_refl _)
  constructor
  · simp only [tableActs,tableAssign,List.cons_append,List.nil_append]
    refine .step (.make _ _ ?_) (.step (.make _ _ ?_) (.step (.popArg _ _ _ ?_ (g _))
      (.step (.make _ _ ?_) (.step (.make _ _ ?_) (.step (.popArg _ _ _ ?_ (g _))
        (.step (.drop _ _ ?_ (g _)) (.step (.drop _ _ ?_ (g _)) (.nil ?_))))))))
    all_goals simp only [used,bulk,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega
  · have e (k : Nat) : consumed (releaseTape (bulk k))=k := by
      rw [releaseTape,micro,consume_join,consume_retire]
      exact Nat.add_zero _
    simp only [amount,tableActs,tableAssign,List.cons_append,List.nil_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,actCost,e]
    omega
#print axioms table_scope

def tableDebit (n D K H : Nat) (on : Bool) :=
  let size := 2*(K+1)*(K+H+1)
  size+size+if on then amount (tableActs n D)-8+2*(D*n) else 0

theorem setup_debit (j : Job T W) :
    let rs := rows T W.robot W.holes
    tableDebit T.vertices.length rs.length (rs.map targets).sum (rs.map holes).sum
      (decide (80≤T.vertices.length))=tableFee j := by
  simp only [tableDebit,tableFee,tableWork,(table_scope ..).2,Nat.add_sub_cancel,Nat.two_mul]
#print axioms setup_debit

def entryLessKeys (j : Job T W) (a : ForwardTables) (B : Nat) :=
  let M := entryWidth j a
  3*(6*M*M)+6*(M+1)+7+seenWork j a+workRear j a B+
    (((attemptsM j a).flatMap issued).map (paidPairs j a B)).sum

theorem entry_debit (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) :
    entryLessKeys j a B+unusedKeys j a (treeRefs j)=
      entryCharge j a (B,bindPath j a (treeRefs j)) := by
  unfold entryLessKeys entryCharge entryWidth
  dsimp only
  rw [← (seen_debit j u).2]
  omega
#print axioms entry_debit

def reduced (j : Job T W) (a : ForwardTables) (parent : Nat) (core : Log) (v : Int) (out : String) :=
  let ds := order j a zeroed
  let ps := bills ds (fun _ => bindPath j a (treeRefs j))
  setupCharge j a parent+(ps.map fun p => entryLessKeys j a p.1).sum+
    (elementSum (decorated core v out)+controlSpend dpStart (tape core))+
    (ds.map (metered j a)).sum

theorem reduced_debit (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (parent : Nat) (core : Log) (v : Int) (out : String)
    (run : Script 0 (tape core) (batches j) (trims j)) :
    let refs := fun _ : Nat => treeRefs j
    let ps := bills (order j a zeroed) (fun k => bindPath j a (refs k))
    let slack := (ps.map fun _ => unusedKeys j a (treeRefs j)).sum+
      (((batches j).map scalarBill).sum-controlSpend dpStart (tape core))
    BoundComparisons j a refs ∧ SourcePasses j ps ∧
    reduced j a parent core v out+slack=sourceCost j parent ps ∧
    reduced j a parent core v out≤1441296000*(T.vertices.length*T.vertices.length)*T.vertices.length := by
  intro refs ps slack
  obtain ⟨h,p,e,b⟩ := (source_debit_steps j u parent core v out run).2 refs
  have m : (ps.map (entryCharge j a)).sum=(ps.map fun p => entryLessKeys j a p.1).sum+
      (ps.map fun _ => unusedKeys j a (treeRefs j)).sum := by
    unfold ps bills
    simp only [List.map_map,Function.comp_def,refs,← entry_debit j u]
    induction (order j a zeroed).zipIdx <;> simp_all only [List.map_nil,List.sum_nil,
      List.map_cons,List.sum_cons] <;> omega
  have hle := scalar_debit run dpStart
  have d : reduced j a parent core v out+slack=debited j a parent core v out refs := by
    simp only [reduced,slack,debited,ps,refs] at m ⊢
    omega
  exact ⟨h,p,d.trans e,Nat.le_trans (Nat.le.intro d) b⟩
#print axioms reduced_debit

end P2775Temporal.Scan.FinalIntegration
