import AFMachineLead
import AFStageSpace
import AFSelectorSpace
import AFPreRunCharge
namespace AFComplete
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFStrictQuadratic

-- This is a deliberately conservative simultaneous-live logical word bill.
-- It charges all selector scratch instances, not their maximum, and includes
-- a separate linear allowance for local metadata. It is not malloc capacity.
def stageMax {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout):Nat :=
  ((exactSourceEvents G s A L).map (stageWorkspace (T:=T) L)).foldl max 0

def ticketWorkspace (L:AFSourceLayout.Layout) (t:AFBridge.Ticket):Nat :=
  let S:=layoutSlice L t
  blockTapeCells (Rows.make S)+parkingSequenceCells t S+(sliceGaps S).sum+2*(S.R+1)+t.2.1+100*(S.N+1)

def ticketMax {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout):Nat :=
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let es:=exactSourceEvents G s A L
  ((actualPropagateTickets n xs (activeTicket n xs es)).map (ticketWorkspace L)).foldl max 0

def leadWorkspace {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout):Nat :=
  4*(wholeFastLabels G s A).length+
  8*(releaseCurves (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole)
      (sourceLeadHoles L) (sourceLeadTasks L) (trueLeadFee L)).length+
  4*(exactSourceInit G s A L).length+20*T.vertices.length

def ordinaryScratch {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout):Nat :=
  selectorCells (sourceLeadCalls G s A L++sourceOrdinarySiteCalls G s A L)
def highScratch {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout):Nat :=
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let es:=exactSourceEvents G s A L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  selectorCells ((geometryCalls n xs es geom).flatMap TicketCall.calls)

def logicalPeakBill {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout):Nat :=
  if s=T.root then 100*(T.vertices.length+3)*(T.vertices.length+3) else
  coreSpace G s A L+2*stageMax G s A L+ticketMax G s A L+leadWorkspace G s A L+
  2*ordinaryScratch G s A L+2*highScratch G s A L+100*(T.vertices.length+3)*(T.vertices.length+3)

theorem max_fold_bound (xs:List Nat) (init limit:Nat) (hi:init≤limit) (h:∀ x∈xs,x≤limit):
    xs.foldl max init≤limit:=by
  induction xs generalizing init with
  | nil=>simpa using hi
  | cons x xs ih=>
    simp only [List.foldl_cons]
    exact ih _ (by have := h x (by simp);omega) (fun x xm=>h x (by simp [xm]))

theorem stage_max_bound {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    stageMax G s A L≤936*(T.vertices.length+3)*(T.vertices.length+3):=by
  apply max_fold_bound _ _ _ (by omega)
  intro x xm
  obtain ⟨e,em,rfl⟩:=List.mem_map.mp xm
  exact Nat.le_trans (source_stage_workspace_bound G vs ns va ha nmax L eq e em)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

theorem ticket_workspace_bound {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (t:AFBridge.Ticket) (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2):
    ticketWorkspace L t≤120*(T.vertices.length+3)*(T.vertices.length+3):=by
  let n:=T.vertices.length
  let S:=layoutSlice L t
  have a:=source_row_tape_space vs va nmax L eq t tm
  have b:=source_parking_space vs va nmax L eq t tm non
  have c: S.N≤n:=(actual_slice_mass_bound vs va nmax L eq t tm).2.2
  change parkingSequenceCells t S≤4*n ∧ (sliceGaps S).sum≤n ∧ S.R+1≤n+1 ∧ t.2.1≤n at b
  change blockTapeCells (Rows.make S)≤(n+1)*(3*n+4) at a
  have d:(n+1)*(3*n+4)≤(n+3)*(4*(n+3)):=Nat.mul_le_mul (by omega) (by omega)
  have e:n+1≤(n+3)*(n+3):=by
    have v:=Nat.mul_le_mul (show n+1≤n+3 by omega) (show 1≤n+3 by omega)
    simpa using v
  have f:(n+3)*(4*(n+3))=4*((n+3)*(n+3)):=by ac_rfl
  rw [f] at d
  unfold ticketWorkspace
  change blockTapeCells (Rows.make S)+parkingSequenceCells t S+(sliceGaps S).sum+2*(S.R+1)+t.2.1+100*(S.N+1)≤120*(n+3)*(n+3)
  rw [Nat.mul_assoc]
  omega

theorem ticket_max_bound {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    ticketMax G s A L≤120*(T.vertices.length+3)*(T.vertices.length+3):=by
  apply max_fold_bound _ _ _ (by omega)
  intro x xm
  obtain ⟨t,tm,rfl⟩:=List.mem_map.mp xm
  obtain ⟨a,b,c⟩:=(actual_propagate_iff _ _ _ t).mp tm
  exact ticket_workspace_bound vs va nmax L eq t a b

theorem lead_workspace_bound {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    leadWorkspace G s A L≤100*(T.vertices.length+3)*(T.vertices.length+3):=by
  let n:=T.vertices.length
  have a:=whole_fast_labels_size G vs va
  have b:=source_initial_space G vs ns va ha nmax L eq
  have r:=release_curve_count (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole) (sourceLeadHoles L) (sourceLeadTasks L) (trueLeadFee L)
  have q:(n+1)*(n+1)≤(n+3)*(n+3):=Nat.mul_le_mul (by omega) (by omega)
  have d:n≤(n+3)*(n+3):=by
    have v:=Nat.mul_le_mul (show n≤n+3 by omega) (show 1≤n+3 by omega)
    simpa using v
  unfold leadWorkspace
  change _≤100*(n+3)*(n+3)
  change (wholeFastLabels G s A).length≤3*(n+1)*(n+1) at a
  change (exactSourceInit G s A L).length≤9*(n+1)*(n+1) at b
  rw [Nat.mul_assoc] at a b ⊢
  omega

theorem logical_peak_bound {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:s≠T.root→L.rows=rows T s A):
    logicalPeakBill G s A L≤1210000000*(T.vertices.length+3)*(T.vertices.length+3):=by
  by_cases same:s=T.root
  · simp [logicalPeakBill,same]
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  · have a:=source_core_space G vs same va ha nmax L (eq same)
    have b:=stage_max_bound G vs same va ha nmax L (eq same)
    have c:=ticket_max_bound G vs va nmax L (eq same)
    have d:=lead_workspace_bound G vs same va ha nmax L (eq same)
    have o:=source_ordinary_scratch G vs same va ha nmax L (eq same)
    have h:=source_segment_scratch G vs same va ha nmax L (eq same)
    change ordinaryScratch G s A L≤_ at o
    change highScratch G s A L≤_ at h
    simp only [logicalPeakBill,same,if_false]
    simp only [Nat.mul_assoc] at a b c d o h ⊢
    omega

-- Exact result and explicit time/space logical accounting in one theorem.
theorem whole_result_time_space {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:s≠T.root→L.rows=rows T s A):
    resultSpec T ⟨s,A⟩ (modeledAnswer G s A L) ∧
      preRunCharge G+modeledCharge G s A L≤50000137*(T.vertices.length+3)*(T.vertices.length+3) ∧
      logicalPeakBill G s A L≤1210000000*(T.vertices.length+3)*(T.vertices.length+3):=by
  have a:=whole_model_charge_with_constructor G vs va ha nmax L eq
  exact ⟨a.1,a.2,logical_peak_bound G vs va ha nmax L eq⟩

#print axioms max_fold_bound
#print axioms stage_max_bound
#print axioms ticket_workspace_bound
#print axioms ticket_max_bound
#print axioms lead_workspace_bound
#print axioms logical_peak_bound
#print axioms whole_result_time_space
end AFComplete
