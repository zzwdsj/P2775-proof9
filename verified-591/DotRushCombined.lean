import FinalIntegrationSourceAudit
import RushOwnersGroups
import RushRearSafeSweep
import RushFrontSafeAccess
import RushContractsBridge
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World}
theorem rush_verified_combined (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧ RunAudit b es v out ∧
      RushOwners.Full b es v out ∧ RushRearSafe.Rear b es v out ∧
      RushFrontSafe.ForwardAudit b es v out ∧ FileSafe b es v out ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b := by
  obtain ⟨es,v,out,run,ea,ra,_,final,ret,_,opt,imp,safe,_⟩ := verified_owners b
  exact ⟨es,v,out,run,ea,ra,RushOwners.from_execution b run,RushRearSafe.rear b run,
    (RushFrontSafe.execution_access b run).1,file_safe b run ea ra,final,ret,opt,imp,safe⟩
#print axioms rush_verified_combined
end P2775Temporal.Scan.FinalIntegration
