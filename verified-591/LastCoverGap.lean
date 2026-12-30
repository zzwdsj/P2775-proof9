import LastCoverWhole
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- A local negative result. Reading line[i] to form the range g[line[i]]
-- is unconditional at 342, before seeing any neighbour. The compressed
-- block reads only line[i-1] and line[i+1], never line[i].
theorem no_collect_line (g : Nat → List Nat) (A : Holes) (k u p d i z : Nat) :
    Op.read "line" i z ∉ TraceFinal.collect g A k u p d := by
  induction k generalizing u p d with
  | zero => simp [TraceFinal.collect]
  | succ k ih =>
    rw [TraceFinal.collect]
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,List.mem_flatMap]
    rintro ((h|⟨v,_,hv⟩)|h)
    · simp at h
    · rcases hv with hv|hv
      · simp at hv
      · split at hv
        · contradiction
        · exact ih _ _ _ hv
    · simp at h

theorem no_current_line (I : InputTree) (l : List Nat) (A : Holes) (i z : Nat) :
    Op.read "line" i z ∉ sideOps I l A i := by
  rw [sideOps]
  intro m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp m
    rcases List.mem_append.mp h with h|h
    · split at h
      · contradiction
      · simp at h; omega
    · split at h
      · contradiction
      · rcases List.mem_append.mp h with h|h
        · split at h <;> simp at h
        · split at h
          · contradiction
          · exact (no_collect_line _ _ _ _ _ _ _ _) h
  · simp at m

open RushRearSafe

-- Locate this particular missing event in the first reverse setup iteration.
-- The exact old sublog is present and the access would be in range.
theorem setup_gap (b : Board I W) {es v out} (run : Executes b zeroed es v out)
    (f : W.holes W.robot=true) (bad : (line I W).all W.holes=false) :
    let l := line I W
    let D := (tab I W).D
    let u := listLine l D
    let block := sideOps I l W.holes D
    Index D l.length ∧ Index u I.n ∧ l[D]?=some u ∧
    (∃ suffix : Log, es=firstLog I W++
      [.vector "side" (.make (D+1)),.vector "tasks" (.make (D+2)),
       .vector "holes" (.make (D+2))]++block++suffix) ∧
    Op.read "line" D u ∉ block ∧ extra (keep block)=[] := by
  intro l D u block
  have idx := on_line b (i:=D) (Nat.le_refl _)
  have lt : D<l.length := by
    have h : Index D l.length := idx.1
    unfold Index at h; omega
  refine ⟨idx.1,idx.2,?_,?_,no_current_line I l W.holes D u,?_⟩
  · unfold u listLine
    rw [List.getElem?_eq_getElem lt]; rfl
  · obtain ⟨ne,eq,_⟩ := enter_job b zeroed f bad
    rw [run.2.1,eq]
    simp only [pre,setup,List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.flatMap_cons,List.append_assoc]
    exact ⟨_,rfl⟩
  · suffices ∀ xs : Log, extra (keep xs)=[] from this block
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih

#print axioms no_collect_line
#print axioms no_current_line
#print axioms setup_gap
end P2775Temporal.Scan.FinalIntegration.LastCover
