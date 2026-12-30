import FinalIntegrationSourceDebit
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Same es, v and output as verified_checkpoint, including early returns.
theorem verified_execution (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ RunAudit b es v out ∧
      (∀ l w s, Executes b zeroed l w s → l=es ∧ w=v ∧ s=out) ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      out=(match b.numeric with
        | none => "No solution!\n"
        | some c => toString (c:Int) ++ "\n") ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b ∧ Initial I W ∧ Branch b es v out ∧ FullDP b es ∧
      (∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t),
        let j := b.job f ne
        ScopeEvidence j (I.tables (line I W) W.holes) ∧
        ∀ x∈j.adj.kids W.robot,
          let z := endpoint j.adj W.robot x
          XorSafe I z.node W.robot z.path ∧
          (chainOps j.adj.g W.holes (decide (3≤(j.adj.g z.node).length)) W.robot ⟨0,0,0⟩
            (z.path++[z.node])).filterMap hAccess=
            z.path++(if 3≤(j.adj.g z.node).length then [z.node] else [])) ∧
      (∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t),
        let t := I.tables (line I W) W.holes
        let j := b.job f ne
        ∀ d∈order j t zeroed, ∀ v∈segments j t d,
          Replay t I.tree.vertices.length (t.count targets 1) (t.count holes 1) v) := by
  obtain ⟨es,v,out,run,rest⟩ := verified_checkpoint b
  exact ⟨es,v,out,run,run_audit b run,rest⟩
#print axioms verified_execution

end P2775Temporal.Scan.FinalIntegration
