import LastContractsStd

namespace P2775Temporal.Scan.FinalIntegration.LastContracts
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
open P2775Temporal.Scan.FinalIntegration
open FinalRushBill
set_option maxHeartbeats 3200000

variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {es : Log} {v : Int} {out : String}

def VectorPublic (xs : List Nat) (v : VectorContract xs) : Prop :=
    v.events = vectorEvents xs v.sort ∧
    v.sort.result = ordered xs ∧
    v.sort.comparisons + v.sort.other ≤ sortCharge xs.length ∧
    v.charge = (v.events.map vectorEventCharge).sum

theorem vector_public (xs : List Nat) (v : VectorContract xs) : VectorPublic xs v := by
  refine ⟨v.events_exact, ?_, ?_, v.charge_exact⟩
  · exact (sort_result xs v.sort).1
  · exact (sort_result xs v.sort).2
#print axioms vector_public

theorem set_public
    (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : SetLog j) (h : NormalSet j a r)
    {p q : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a = p ++ .emplace z b :: q)
    (ys : List Seed) (rep : ys.Perm (liveNodes p z)) :
    ∃ (e : Emplace j z) (log : List (Bool × Nat)), e.before = ys ∧
    e.after.Perm (liveNodes p z ++ (if b = true then [z] else [])) ∧
      e.second = b ∧ Reads (seedVectors j z) (directions j a r z) log ∧
      2 * payload j z + (log.map Prod.snd).sum ≤ 4 * signature T.vertices.length := by
  obtain ⟨e,be,ae,se,log,rd,le⟩ := h cut ys rep
  subst be
  have pub := public_cut j u r cut e (by simpa using rep) log rd
  refine ⟨e,log,rfl,pub.2.2.1,pub.1,rd,pub.2.2.2.2.2⟩
#print axioms set_public

theorem control_public (n : Nat) (c : ControlContract n) :
    c.events = controlEvents n ∧ c.charge = (c.events.map ControlEvent.charge).sum :=
  ⟨c.events_exact,c.charge_exact⟩
#print axioms control_public

structure ReportedModel (b : Board I W) (es : Log) (v : Int) (out : String) where
  library : NormalLibrary b
  trace : FinalRushExpr.EveryRound b es v out
  bill_exact : normalSourceBill b v out library =
    caseSpend b v out library.choices

noncomputable def reportedModel (b : Board I W) (es : Log) (v : Int) (out : String)
    (trace : FinalRushExpr.EveryRound b es v out) : ReportedModel b es v out :=
  { library := canonicalNormalLibrary b
    trace := trace
    bill_exact := normalSourceBill_exact b v out (canonicalNormalLibrary b) }

theorem reported_model_inhabited
    (b : Board I W) (es : Log) (v : Int) (out : String)
    (trace : FinalRushExpr.EveryRound b es v out) :
    Nonempty (ReportedModel b es v out) :=
  ⟨reportedModel b es v out trace⟩
#print axioms reported_model_inhabited

def ModelCorrespondence (b : Board I W) (es : Log) (v : Int) (out : String)
    (M : ReportedModel b es v out) : Prop :=
    FinalRushExpr.EveryRound b es v out ∧
    (∀ xs : List Nat, ∃ c : VectorContract xs, VectorPublic xs c) ∧
    (∀ f : W.holes W.robot = true, ∀ ne : W.robot ≠ I.t, ∀ k : Nat,
      NormalSet (b.job f ne) (I.tables (line I W) W.holes)
        (M.library.choices f ne k)) ∧
    normalSourceBill b v out M.library = caseSpend b v out M.library.choices

theorem model_correspondence
    (b : Board I W) (es : Log) (v : Int) (out : String)
    (M : ReportedModel b es v out)
    (u : Located (I.tables (line I W) W.holes) I.tree.vertices.length 1
      (rows I.tree W.robot W.holes)) : ModelCorrespondence b es v out M := by
  unfold ModelCorrespondence
  refine ⟨M.trace, ?_, ?_, M.bill_exact⟩
  · intro xs
    exact ⟨M.library.sort_contract xs, vector_public xs _⟩
  · intro f ne k
    exact M.library.set_contract f ne k
#print axioms model_correspondence

theorem verified_last_contracts (b : Board I W) :
    ∃ es v out,
      Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧
      RunAudit b es v out ∧ RushOwners.Full b es v out ∧
      RushRearSafe.Rear b es v out ∧ RushFrontSafe.ForwardAudit b es v out ∧
      FileSafe b es v out ∧ FinalRushExpr.Whole b es ∧
      FinalRushExpr.ByPosition b es ∧ FinalRushExpr.EveryRound b es v out ∧
      (∀ f : W.holes W.robot = true, (line I W).all W.holes = false →
        ∃ ne : W.robot ≠ I.t,
          FinalRushLife.Common (b.job f ne) (I.tables (line I W) W.holes)
            (solve b zeroed).1 (instanceFlow b v out)) ∧
      b.finalCode zeroed = some v ∧ v = returnCode b.numeric ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v = (c : Int) ∧ c ≤ B) ∧
      (v = -1 ↔ ∀ B, ¬ I.within W B) ∧ Safety b ∧
      (∃ M : ReportedModel b es v out, ModelCorrespondence b es v out M) ∧
      (∀ r : Library b, caseSpend b v out r <
        28825920241 * cube I.n) := by
  obtain ⟨es,v,out,run,ea,ra,own,rear,front,fs,whole,pos,round,fin,ret,opt,no,neg,safety,budget⟩ :=
    verified_final_parallel b
  refine ⟨es,v,out,run,ea,ra,own,rear,front,fs,whole,pos,round,fin,ret,opt,no,neg,safety,?_,budget⟩
  exact ⟨reportedModel b es v out round,
    model_correspondence b es v out (reportedModel b es v out round)
      (I.located b.start (I.path_spec b.start) W.holes)⟩
#print axioms verified_last_contracts

end P2775Temporal.Scan.FinalIntegration.LastContracts
