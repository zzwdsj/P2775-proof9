import FinalIntegrationOwnerStep
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Count only element materializations and retirements. The scalar part
-- of batchFee remains separate, including unused allowances on empty batches.
def spend (s : TraceFinal.Caps) : List Change → Nat
  | [] => 0
  | e::es => width e * consumed (effects s e) + spend (change s e) es

theorem spend_append (s : TraceFinal.Caps) (x y : List Change) :
    spend s (x++y)=spend s x+spend (x.foldl change s) y := by
  induction x generalizing s with
  | nil => simp [spend]
  | cons e x ih => rw [List.cons_append,spend,spend,ih,List.foldl_cons,Nat.add_assoc]
#print axioms spend_append

theorem push_single (f : VecOp → Change) (i : Nat) : pushes f i 1=[f (.push i)] := rfl
#print axioms push_single

theorem spend_rows (s : TraceFinal.Caps) (n : Nat) :
    spend s (pushes .row 0 n)+44*s.rows.moved=22*n+44*(s.rows.batch n).moved := by
  induction n with
  | zero => simp [pushes,spend,Vec.batch]
  | succ n ih =>
    rw [push_join,spend_append,push_row]
    simp only [push_single,spend,width,effects,focus,operand,Vec.batch,Nat.zero_add]
    have := consume_push (s.rows.batch n) n
    omega
#print axioms spend_rows

theorem spend_cur (s : TraceFinal.Caps) (n : Nat) :
    spend s (pushes .cur 0 n)+10*s.cur.moved=5*n+10*(s.cur.batch n).moved := by
  induction n with
  | zero => simp [pushes,spend,Vec.batch]
  | succ n ih =>
    rw [push_join,spend_append,push_cur]
    simp only [push_single,spend,width,effects,focus,operand,Vec.batch,Nat.zero_add]
    have := consume_push (s.cur.batch n) n
    omega
#print axioms spend_cur

def elementBill (c : Phys.Caps) (b : Phys.Batch) :=
  44*(b.1+(buffers c b).1.moved)+10*(b.2+(buffers c b).2.moved)

theorem flush_spend (c : Carry) (old : Nat) (b : Phys.Batch) :
    spend (c.atSize old) (flushing old b)+5*b.2=5*old+elementBill c.cap b := by
  let v : TraceFinal.Caps := ⟨⟨0,max c.cap.2 b.1,c.moved.2⟩,(c.atSize old).rows.batch b.1⟩
  have x := spend_rows (c.atSize old) b.1
  have y := spend_cur v b.2
  simp only [flushing,spend_append,List.foldl_append,push_row,push_cur,List.foldl_cons,List.foldl_nil,
    spend,width,effects,focus,operand,change,applyVec]
  simp only [v,Carry.atSize,elementBill,buffers,consume_reserve ⟨0,c.cap.2,c.moved.2⟩ b.1 rfl,micro.eq_2,consume_retire,
    cumulative _ c.moved.1,cumulative _ c.moved.2] at x y ⊢
  omega
#print axioms flush_spend

theorem entry_spend (c : Carry) (n : Nat) :
    spend (c.atSize 0) (pushes .cur 0 n)+5*n=elementBill c.cap (0,n) := by
  have h := spend_cur (c.atSize 0) n
  simp only [Carry.atSize,elementBill,buffers,Vec.batch.eq_1,Nat.max_zero,cumulative _ c.moved.2] at h ⊢
  omega
#print axioms entry_spend

def scalarBill (b : Phys.Batch) := b.1+3*b.2+4

theorem split_batch (c : Phys.Caps) (b : Phys.Batch) (t : Nat) :
    batchFee c b t=elementBill c b+scalarBill b := by
  unfold batchFee elementBill scalarBill
  dsimp only
  omega
#print axioms split_batch

theorem join_release (c : Phys.Caps) (bs cs : List Phys.Batch) (us vs : List Nat)
    (len : us.length=bs.length) :
    releaseFee c (bs++cs) (us++vs)=releaseFee c bs us+releaseFee (Phys.travel c bs).1 cs vs := by
  induction bs generalizing c us with
  | nil => cases us <;> simp_all [releaseFee,Phys.travel]
  | cons b bs ih =>
    cases us with
    | nil => simp at len
    | cons u us =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.cons_append,releaseFee,List.tail_cons,Phys.travel,List.headD_cons,ih _ us len,
        Nat.add_assoc]
#print axioms join_release

theorem Script.debit_steps {n : Nat} {es : List Change} {bs : List Phys.Batch} {ts : List Nat}
    (h : Script n es bs ts) (c : Carry) :
    ts.length=bs.length ∧
    spend (c.atSize n) es + (bs.map scalarBill).sum=5*n+releaseFee c.cap bs ts := by
  induction h generalizing c with
  | nil => simp [spend,releaseFee]
  | clear old =>
    simp [spend,effects,focus,operand,width,micro,consume_retire,releaseFee]
  | @beginPass es bs ts k _ ih =>
    obtain ⟨len,eq⟩ := ih (carryStep c (0,k))
    refine ⟨by simp [len],?_⟩
    rw [spend_append,carry_entry,releaseFee,split_batch,List.map_cons,List.sum_cons]
    have f := entry_spend c k
    simp only [carryStep,List.tail_cons] at eq ⊢
    omega
  | @emit es bs ts old b _ ih =>
    obtain ⟨len,eq⟩ := ih (carryStep c b)
    refine ⟨by simp [len],?_⟩
    rw [spend_append,carry_flush,releaseFee,split_batch,List.map_cons,List.sum_cons]
    have f := flush_spend c old b
    simp only [carryStep,List.tail_cons] at eq ⊢
    omega
  | @shrink es bs ts old b k le _ ih =>
    obtain ⟨len,eq⟩ := ih (carryStep c b)
    refine ⟨by simp [len],?_⟩
    rw [spend_append,List.foldl_append,spend_append,carry_flush,releaseFee,split_batch,List.map_cons,List.sum_cons]
    have f := flush_spend c old b
    change spend _ _ + (5*consumed (retire b.2 k)+0) + spend ((carryStep c b).atSize k) es + _ = _
    rw [consume_retire]
    simp only [carryStep,List.tail_cons] at eq ⊢
    omega
  | @link old x y bs cs us vs f g ih ig =>
    obtain ⟨l,e⟩ := ih c
    obtain ⟨r,d⟩ := ig (bs.foldl carryStep c)
    refine ⟨by simp [l,r],?_⟩
    rw [spend_append,f.run,List.map_append,sum_append,join_release _ _ _ _ _ l]
    rw [carry_travel] at d
    omega
#print axioms Script.debit_steps

end P2775Temporal.Scan.FinalIntegration
