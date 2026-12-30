import FinalIntegrationPassTape
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Persistent counters are separate from each batch's local Vec.moved.
structure Carry where
  cap : Phys.Caps
  moved : Phys.Caps

def Carry.atSize (c : Carry) (old : Nat) : TraceFinal.Caps :=
  ⟨⟨old,c.cap.2,c.moved.2⟩,⟨0,c.cap.1,c.moved.1⟩⟩

def carryStep (c : Carry) (b : Phys.Batch) : Carry :=
  ⟨retained c.cap b,(c.moved.1+(buffers c.cap b).1.moved,c.moved.2+(buffers c.cap b).2.moved)⟩

theorem carry_travel (bs : List Phys.Batch) (c : Carry) :
    (bs.foldl carryStep c).cap=(Phys.travel c.cap bs).1 := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => exact ih (carryStep c b)
#print axioms carry_travel

theorem cumulative (c m k : Nat) :
    (Vec.mk 0 c m).batch k=
      ⟨k,((Vec.mk 0 c 0).batch k).cap,m+((Vec.mk 0 c 0).batch k).moved⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := (grow ⟨0,c,0⟩ k (Nat.zero_le _)).1
    simp only [Nat.zero_add] at e
    simp only [Vec.batch,ih,Vec.push,e]
    split <;> simp only [Nat.add_assoc]
#print axioms cumulative

theorem push_cur (k i : Nat) (s : TraceFinal.Caps) :
    (pushes .cur i k).foldl change s=⟨s.cur.batch k,s.rows⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [push_join,List.foldl_append,ih]; rfl
#print axioms push_cur

theorem push_row (k i : Nat) (s : TraceFinal.Caps) :
    (pushes .row i k).foldl change s=⟨s.cur,s.rows.batch k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [push_join,List.foldl_append,ih]; rfl
#print axioms push_row

theorem carry_entry (n : Nat) (c : Carry) :
    (pushes .cur 0 n).foldl change (c.atSize 0)=(carryStep c (0,n)).atSize n := by
  rw [push_cur]
  simp only [Carry.atSize,carryStep,retained,buffers,Nat.max_zero,Vec.batch,Nat.add_zero]
  rw [cumulative]
#print axioms carry_entry

theorem carry_flush (old : Nat) (b : Phys.Batch) (c : Carry) :
    (flushing old b).foldl change (c.atSize old)=(carryStep c b).atSize b.2 := by
  simp only [flushing,List.foldl_append,push_row,push_cur,List.foldl_cons,List.foldl_nil,
    change,applyVec,Carry.atSize,carryStep,retained,buffers]
  rw [cumulative _ c.moved.2,cumulative _ c.moved.1]
#print axioms carry_flush

theorem Script.run {n : Nat} {es : List Change} {bs : List Phys.Batch} {ts : List Nat}
    (h : Script n es bs ts) (c : Carry) :
    es.foldl change (c.atSize n)=(bs.foldl carryStep c).atSize 0 := by
  induction h generalizing c with
  | nil => rfl
  | clear => rfl
  | beginPass _ ih => rw [List.foldl_append,carry_entry]; exact ih _
  | emit _ _ _ ih => rw [List.foldl_append,carry_flush]; exact ih _
  | shrink _ _ _ _ _ ih => rw [List.foldl_append,List.foldl_append,carry_flush]; exact ih _
  | link _ _ ih ig => rw [List.foldl_append,List.foldl_append,ih,ig]
#print axioms Script.run

theorem pass_capacity (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {d : StageData} (m : d∈roundsUsed j) (c : Carry) :
    replayCapacity (bodyLog j a zeroed d) (c.atSize 0)=
      ((stageBatches j d).foldl carryStep c).atSize 0 := by
  rw [replay_tape,(pass_script j u m).run, (pass_projection j u zeroed m).2.1]
#print axioms pass_capacity

def initialCarry : Carry := ⟨(0,0),(0,0)⟩

theorem driver_capacity (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    let s := replayCapacity (driver j a zeroed).1 (fresh (0,0) 0)
    s=((batches j).foldl carryStep initialCarry).atSize 0 ∧
    capsOf s=(Phys.travel (0,0) (batches j)).1 ∧ s.cur.size=0 ∧ s.rows.size=0 := by
  intro s
  have h : s=((batches j).foldl carryStep initialCarry).atSize 0 := by
    unfold s
    rw [replay_tape]
    exact (driver_script j u).run initialCarry
  rw [h]
  exact ⟨rfl,carry_travel _ initialCarry,rfl,rfl⟩
#print axioms driver_capacity
end P2775Temporal.Scan.FinalIntegration
