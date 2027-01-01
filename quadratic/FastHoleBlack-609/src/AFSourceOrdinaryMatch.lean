import AFExactSelectorMatch
import AFSparseKernel
import TreeLayers
namespace P2775Temporal.AFBridge
open P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (layerRows LayerUnit)
open AFPhysicalCorridor AFOrdinaryPhysical AFOrdinaryComplete AFSparse AFSparseSource AFSparseKernel AFReadyDispatch

theorem batch_picks_selector_match (pref:Int→Int) (mode:BatchMode) (holes tasks B:Nat) (xs:List CurveRecord)
    (kernel:∀ q∈actualRuns xs,RowKernel pref slope q (makeBatchGroup mode holes tasks B q)) :
    batchPicks mode holes tasks B xs (exactOrdinaryRule pref)=batchPicks mode holes tasks B xs (actual pref slope) := by
  unfold batchPicks
  apply flatmap_on
  intro q qm
  dsimp only
  rw [exact_ordinary_selector pref q (makeBatchGroup mode holes tasks B q) (kernel q qm)
      ((actual_runs_exact xs).shifts q qm).2]
  rfl

theorem batch_labels_selector_match (pref:Int→Int) (mode:BatchMode) (holes tasks B:Nat) (xs:List CurveRecord)
    (kernel:∀ q∈actualRuns xs,RowKernel pref slope q (makeBatchGroup mode holes tasks B q)) :
    batchLabels mode holes tasks B xs (exactOrdinaryRule pref) pref=batchLabels mode holes tasks B xs (actual pref slope) pref := by
  unfold batchLabels
  rw [batch_picks_selector_match pref mode holes tasks B xs kernel]

theorem station_selector_match (r:Layer) (fs:List Label) (holes tasks:Nat)
    (kernel:StationKernels r fs holes tasks slope) :
    stationAfter fs r.realHole.toNat r.side.length holes tasks (prefixFee r) (exactOrdinaryRule (prefixFee r))=
      stationDo r fs holes tasks slope := by
  unfold stationDo stationAfter stationRaw
  rw [batch_labels_selector_match _ .debt _ _ _ _ kernel.debt,
      batch_labels_selector_match _ .extra _ _ _ _ kernel.extra]

theorem corridor_selector_match (rs:List Layer) (fs:List Label) (holes tasks:Nat)
    (kernel:∀ q∈actualRuns (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)),
      RowKernel tri slope q (makeBatchGroup .release holes tasks rs.length q)) :
    corridorAfter fs rs.length (H rs) holes tasks (chainFee rs) tri (exactOrdinaryRule tri)=chainDo rs fs holes tasks slope := by
  unfold chainDo corridorAfter corridorRaw
  rw [batch_labels_selector_match _ .release _ _ _ _ kernel]

theorem countTrue_layers (rs:List Layer) : H rs=rs.countP Layer.realHole := by
  unfold H hs
  have h:(AFKernels.countTrue (rs.map Layer.realHole):Int)=(rs.countP Layer.realHole:Int):=by
    induction rs with
    | nil=>rfl
    | cons r rs ih=>
      cases he:r.realHole <;> simp [AFKernels.countTrue,he,ih,Int.add_comm]
  omega

theorem source_station_sorted {T:RootedTree} {s:Nat} {A:Holes} (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (i:Nat) (hi:i<L.units.length):
    L.units[i].station.side.Pairwise (·≤·) := by
  have h:=source_unit_row_mem L L.units[i] (List.getElem_mem hi)
  rw [eq] at h
  obtain ⟨j,jm,e⟩:=List.mem_map.mp h
  rw [←e]
  exact (Scan.side_sorted vs va j).1

theorem source_side_original {T:RootedTree} {s:Nat} {A:Holes} (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (i:Nat) (hi:i<L.units.length):
    sourceSide L.units i=L.units[i].station.side := by
  have sort:=source_station_sorted vs va L eq i hi
  apply List.Perm.eq_of_sorted (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
  · exact source_side_sorted L.units i
  · exact sort
  · unfold sourceSide
    simp only [List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
    exact List.mergeSort_perm _ _

theorem source_pref_exact {T:RootedTree} {s:Nat} {A:Holes} (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (i:Nat) (hi:i<L.units.length):
    trueStationPrefix L i=prefixFee L.units[i].station := by
  funext m
  unfold trueStationPrefix sourceDepth prefixFee
  rw [source_side_original vs va L eq i hi]

theorem source_unit_len_bound {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (i:Nat) (hi:i<L.units.length) :
    L.units[i].station.side.length≤T.vertices.length ∧ L.units[i].corridor.length≤T.vertices.length := by
  have mass:=source_layout_mass L
  rw [eq] at mass
  have cap:=Scan.capacity_totals (A:=A) vs va
  dsimp only at cap
  unfold AFShort.localWeight at mass
  have m:L.units[i].weight∈L.units.map LayerUnit.weight:=List.mem_map.mpr ⟨_,List.getElem_mem hi,rfl⟩
  have le:∀ xs:List Nat,∀ a∈xs,a≤xs.sum:=by
    intro xs
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      intro a am
      rcases List.mem_cons.mp am with rfl|am
      · simp
      · have h:=ih a am;simp;omega
  have bound:=le _ _ m
  have hb:L.units[i].weight≤T.vertices.length:=by omega
  unfold LayerUnit.weight LayerUnit.rows at hb
  simp only [List.length_cons] at hb
  omega

#print axioms batch_picks_selector_match
#print axioms batch_labels_selector_match
#print axioms station_selector_match
#print axioms corridor_selector_match
#print axioms countTrue_layers
#print axioms source_station_sorted
#print axioms source_side_original
#print axioms source_pref_exact
#print axioms source_unit_len_bound
end P2775Temporal.AFBridge