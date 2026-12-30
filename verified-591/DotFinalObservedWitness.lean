import DotFinalSameWitness
import AuditSetupObserver

namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal LastCover
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World}

theorem verified_final_observed_witness (b : Board I W) :
  ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧ RunAudit b es v out ∧
    RushOwners.Full b es v out ∧ RushRearSafe.Rear b es v out ∧ RushFrontSafe.ForwardAudit b es v out ∧
    FileSafe b es v out ∧ FinalRushExpr.Whole b es ∧ FinalRushExpr.ByPosition b es ∧
    FinalRushExpr.EveryRound b es v out ∧
    (∀ (f : W.holes W.robot=true) (bad : (line I W).all W.holes=false), ∃ ne : W.robot≠I.t,
      FinalRushLife.Common (b.job f ne) (I.tables (line I W) W.holes) (solve b zeroed).1 (instanceFlow b v out)) ∧
    FinalRushLife.Result b es v out ∧ b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
    (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
    (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b ∧
    (∀ r : FinalRushBill.Library b,
      FinalRushBill.caseSpend b v out r < 28825920241*FinalRushBill.cube I.n) ∧
    view (capacityPass dpStart (sourceObserved b v out))=es ∧
    (∃ r : FinalRushBill.Library b, r=FinalRushBill.witnessLibrary b ∧
      FinalRushBill.caseSpend b v out r < 28825920241*FinalRushBill.cube I.n) := by
  obtain ⟨es,v,out,run,ea,ra,own,rear,front,fs,whole,pos,round,common,life,fin,ret,opt,no,safe,bound,lib⟩ :=
    verified_final_same_witness b
  exact ⟨es,v,out,run,ea,ra,own,rear,front,fs,whole,pos,round,common,life,fin,ret,opt,no,safe,bound,
    source_observed_view b run,lib⟩

#print axioms verified_final_observed_witness
end P2775Temporal.Scan.FinalIntegration
