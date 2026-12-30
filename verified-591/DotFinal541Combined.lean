import FinalRushExprExact
import FinalRushLifePath
import FinalRushBillPublic
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World}
theorem verified_final_parallel (b : Board I W) :
  ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧ RunAudit b es v out ∧
    RushOwners.Full b es v out ∧ RushRearSafe.Rear b es v out ∧ RushFrontSafe.ForwardAudit b es v out ∧
    FileSafe b es v out ∧ FinalRushExpr.Whole b es ∧ FinalRushExpr.ByPosition b es ∧
    FinalRushExpr.EveryRound b es v out ∧ (∀ (f : W.holes W.robot=true) (bad : (line I W).all W.holes=false), ∃ ne : W.robot≠I.t, FinalRushLife.Common (b.job f ne) (I.tables (line I W) W.holes) (solve b zeroed).1 (instanceFlow b v out)) ∧
    b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
    (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
    (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b ∧
    (∀ r : FinalRushBill.Library b, FinalRushBill.caseSpend b v out r < 28825920241*FinalRushBill.cube I.n) := by
  obtain ⟨es,v,out,run,ea,ra,own,rear,front,fs,whole,pos,round,fin,ret,opt,no,safe⟩ := FinalRushExpr.combined b
  exact ⟨es,v,out,run,ea,ra,own,rear,front,fs,whole,pos,round,(fun f bad => FinalRushLife.from_audits b own fs (whole_capacity b run) run f bad),fin,ret,opt,no,safe,
    fun r => (FinalRushBill.cubic b run ra fs r).2⟩
#print axioms verified_final_parallel
end P2775Temporal.Scan.FinalIntegration
