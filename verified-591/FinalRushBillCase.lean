import FinalRushBillLedger
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

abbrev Library (b : Board I W) :=
  (f : W.holes W.robot=true) → (ne : W.robot≠I.t) → Choices (b.job f ne)

noncomputable def solverSpend (b : Board I W) (v : Int) (out : String) (r : Library b) :=
  if f : W.holes W.robot=true then
    if (line I W).all W.holes then 0 else
    if ne : W.robot≠I.t then
      net (b.job f ne) (I.tables (line I W) W.holes) (r f ne)
        (solve b zeroed).1 v out (sourceBody b)
    else 0
  else 0

noncomputable def caseSpend (b : Board I W) (v : Int) (out : String) (r : Library b) :=
  shell I W v+solverSpend b v out r

def cube (n : Nat) := n*n*n

theorem retry_exact (j : Job T W) (d : StageData) :
    retrySpend j d=1+(RushFrontSafe.leave j d).length := by
  simp only [retrySpend,RushFrontSafe.leave]
  split <;> simp [List.length_append,Nat.add_assoc]
#print axioms retry_exact

theorem run_bound (b : Board I W) {es v out} (run : Executes b zeroed es v out)
    (ra : RunAudit b es v out) (fs : FileSafe b es v out) (r : Library b) :
    solverSpend b v out r≤28825920000*cube I.n := by
  have dp := whole_capacity b run
  have same : tape es=tape (solve b zeroed).1 := by
    rw [run.2.1,tape,strip_app]; exact List.append_nil _
  simp only [FullDP,same] at dp
  simp only [FileSafe] at fs
  simp only [RunAudit] at ra
  have h := fs.2.2.2.2.2
  have a := ra.2.2
  unfold solverSpend
  split
  · rename_i f
    rw [dif_pos f] at h a dp
    split
    · exact Nat.zero_le _
    · rename_i g
      rw [if_neg g] at h a dp
      obtain ⟨ne,eq,_⟩ := h
      obtain ⟨_,_,_,_,debit⟩ := a
      obtain ⟨_,script,_⟩ := dp
      rw [dif_pos ne]
      have u := I.located b.start (I.path_spec b.start) W.holes
      have le := (all_debits (b.job f ne) u (r f ne) (solve b zeroed).1 v out
        (sourceBody b) I.n eq script debit).2
      rw [show I.tree.vertices.length=I.n from List.length_range] at le
      simpa only [cube,Nat.mul_assoc] using le
  · exact Nat.zero_le _
#print axioms run_bound

theorem cubic (b : Board I W) {es v out} (run : Executes b zeroed es v out)
    (ra : RunAudit b es v out) (fs : FileSafe b es v out) (r : Library b) :
    caseSpend b v out r≤28825920240*cube I.n ∧
    caseSpend b v out r<28825920241*cube I.n := by
  have n := (RushRearSafe.input_safe b).1
  have pos : 0<cube I.n := Nat.mul_pos (Nat.mul_pos n n) n
  have sq : I.n*I.n≤cube I.n := by
    simpa only [Nat.mul_one,cube] using Nat.mul_le_mul_left (I.n*I.n) (show 1≤I.n from n)
  have x := shell_le b v
  have y := run_bound b run ra fs r
  unfold caseSpend
  omega
#print axioms cubic

theorem verified (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧ RunAudit b es v out ∧
      RushOwners.Full b es v out ∧ RushRearSafe.Rear b es v out ∧
      RushFrontSafe.ForwardAudit b es v out ∧ FileSafe b es v out ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b ∧
      ∀ r : Library b, caseSpend b v out r<28825920241*cube I.n := by
  obtain ⟨es,v,out,run,ea,ra,own,rear,front,fs,fin,ret,opt,no,safe⟩ := rush_verified_combined b
  exact ⟨es,v,out,run,ea,ra,own,rear,front,fs,fin,ret,opt,no,safe,
    fun r => (cubic b run ra fs r).2⟩
#print axioms verified

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
