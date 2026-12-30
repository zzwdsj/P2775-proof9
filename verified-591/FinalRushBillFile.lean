import FinalRushBillCase
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

open RushRearSafe

abbrev Runs := List (Log × Int × String)
-- Index by the number of remaining instances, so even identical inputs
-- may use different library traces.
abbrev FileLibrary := Nat → (c : RushRearSafe.Case) → Library c.board

-- Costs are tied to the matching output, in the same order as token parsing.
-- ios::sync_with_stdio(false), cin.tie(nullptr) and the failing EOF header
-- are charged once per file, even for a file with zero instances.
def overhead := 2+finishFile.length

inductive Receipts (r : FileLibrary) : List RushRearSafe.Case → Runs → List Nat → Prop where
  | nil : Receipts r [] [] []
  | cons (c : RushRearSafe.Case) {cs xs fees es v out} :
      Executes c.board zeroed es v out → RunAudit c.board es v out →
      FileSafe c.board es v out → RushRearSafe.Rear c.board es v out →
      RushFrontSafe.ForwardAudit c.board es v out →
      Receipts r cs xs fees →
      Receipts r (c::cs) ((es,v,out)::xs) (caseSpend c.board v out (r cs.length c)::fees)

def sizes3 (cs : List RushRearSafe.Case) := (cs.map fun c => cube c.tree.n).sum

theorem receipts_le {r : FileLibrary} {cs : List RushRearSafe.Case} {runs fees}
    (h : Receipts r cs runs fees) :
    fees.length=cs.length ∧ runs.length=cs.length ∧
      overhead+fees.sum≤4+28825920240*sizes3 cs := by
  induction h with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | @cons c cs xs fees es v out run ra fs _ _ _ ih =>
    have le := (cubic c.board run ra fs (r cs.length c)).1
    simp only [List.length_cons,List.sum_cons,sizes3,List.map_cons,show overhead=4 by rfl] at ih ⊢
    omega
#print axioms receipts_le

theorem file (cs : List RushRearSafe.Case) :
    ∃ runs, Main (cs.flatMap tokens) runs ∧
      ∀ r : FileLibrary, ∃ fees, Receipts r cs runs fees ∧
        overhead+fees.sum≤4+28825920240*sizes3 cs := by
  induction cs with
  | nil =>
    refine ⟨[],.eof rfl,fun _ => ⟨[],.nil,Nat.le_refl _⟩⟩
  | cons c cs ih =>
    obtain ⟨xs,h,w⟩ := ih
    obtain ⟨es,v,out,run,_,ra,_,rear,front,fs,_⟩ := FinalRushBill.verified c.board
    have rows := read_rows c.tree c.world (List.range c.tree.n) (cs.flatMap tokens)
    rw [List.length_range] at rows
    refine ⟨_,.step c rfl rows (input_safe c.board) (RushRearSafe.entry c.board run) h,?_⟩
    intro r
    obtain ⟨fees,rest,_⟩ := w r
    have hist := Receipts.cons c run ra fs rear front rest
    exact ⟨_,hist,(receipts_le hist).2.2⟩
#print axioms file

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
