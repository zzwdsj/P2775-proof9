import AFParamSourceInputs
import AFParamHighCover
namespace AFParamEvents
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (layerRows LayerUnit beforeAt afterAt)
open AFPhysicalCorridor AFOrdinaryPhysical AFOrdinaryComplete AFSparse AFSparseSource AFSparseKernel AFReadyDispatch
open AFPricePhysical AFMainLocal
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem event_index {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout)
    (e:StageEvent) (em:e∈AFParameterExecution.parameterEvents G s A C L):e.index<L.units.length:=by
  have h:=exact_event_index_range C (layoutSchedule T.vertices.length L) (layoutWins L)
    (AFParameterGeometry.geometry C L) 0 (AFParameterGeometry.sites T.vertices.length C L) (AFParameterStart.init G s A C L) [] e em
  simpa [AFParameterGeometry.sites] using h.2

theorem event_cost {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (C:Nat) (hc:C≤T.vertices.length)
    (e:StageEvent) (em:e∈AFParameterExecution.parameterEvents G s A C L):
    CostRange 0 (sourceCostLimit L e.index) e.kept:=by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let geom:=AFParameterGeometry.geometry C L
  let fs:=AFParameterStart.init G s A C L
  have cap:trimCap C fs:=(AFParameterStart.init_bounds G s A C L).1
  have cost:=AFParameterCosts.param_initial_cost G vs ns va ha nmax L eq C hc (exactOrdinaryRule trueLeadTriangle)
  have h:=AFParameterCausal.parameter_causal_all_cost vs va nmax L eq C hc 0 L.units.length (by omega) fs cap cost [] (by simp [writesCap]) (by simp [WritesCost])
  have id:(List.range' 0 L.units.length).map (AFParameterGeometry.site N C L)=AFParameterGeometry.sites N C L:=by
    simp [AFParameterGeometry.sites,List.range_eq_range']
  dsimp only at h
  rw [id] at h
  change e∈(runCausalExact C xs wins geom 0 (AFParameterGeometry.sites N C L) fs []).map Prod.fst at em
  obtain ⟨p,pm,rfl⟩:=List.mem_map.mp em
  exact (h p pm).1

theorem event_fields {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (C:Nat) (hc:C≤T.vertices.length) (e:StageEvent) (em:e∈AFParameterExecution.parameterEvents G s A C L):
    inputCap C (AFParameterGeometry.site T.vertices.length C L e.index).P e.kept ∧
    e.out=exactSiteAfter (AFParameterGeometry.site T.vertices.length C L e.index) e.kept :=by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let geom:=AFParameterGeometry.geometry C L
  let fs:=AFParameterStart.init G s A C L
  let i:=e.index
  let a:=AFParameterGeometry.site N C L i
  have hi:i<L.units.length:=event_index G s A C L e em
  have cap:trimCap C e.kept:=((AFParameterExecution.parameter_source_valid G vs ns va ha nmax C hc L eq).2.2 e em).1
  have h:=event_exact_out C xs wins geom 0 (AFParameterGeometry.sites N C L) fs [] e em
  obtain ⟨b,be,oe⟩:=h.2
  change (AFParameterGeometry.sites N C L)[e.index-0]?=some b at be
  have hi':e.index<L.units.length:=hi
  simp [AFParameterGeometry.sites,List.getElem?_map,List.getElem?_range hi'] at be
  have out:e.out=exactSiteAfter a e.kept:=by rw [oe,←be]
  have len:wins.length=xs.length:=by simp [wins,xs,layoutWins,window_length,layout_schedule_length]
  have li:i<xs.length:=by rw [layout_schedule_length]; exact hi
  have all:inputCap C a.P e.kept:=by
    refine ⟨fun v vm=>(cap v vm).1,fun v vm=>(cap v vm).2,?_⟩
    intro v vm
    have c:=cap v vm
    have z:=keep_actual_band C xs wins len i li v c.1 c.2.1 c.2.2 (h.1 v vm)
    rw [AFParameterGeometry.site_width N C L i hi]
    exact z
  exact ⟨all,out⟩

theorem event_ordinary {T:RootedTree} {W:World}
    (G:Scan.Adj T) (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T W.robot W.holes)
    (C B:Nat) (hc:C≤T.vertices.length) (cc:OptimalCappedBudget.cap G W≤C)
    (opt:TeachingOptFilter.Opt T W B)
    (e:StageEvent) (em:e∈AFParameterExecution.parameterEvents G W.robot W.holes C L)
    (hi:e.index<L.units.length)
    (real:∀ v∈e.kept,RealEntry T W.robot W.holes (beforeAt L.leading L.units e.index) (asEntry v)):
    AFParamDispatch.UnitInputs L.units[e.index] (L.units.drop (e.index+1)) L.terminal e.kept C
      (AFParameterGeometry.site T.vertices.length C L e.index).P slope ((B:Int)-T.dep W.robot) ∧
    e.out=AFParamDispatch.unitDo C L.units[e.index] (L.units.drop (e.index+1)) L.terminal e.kept slope:=by
  have h:=event_fields G vs ns va ha nmax L eq C hc e em
  have q:=AFParamSourceInputs.source_ordinary_inputs G vs ns va ha C B hc cc opt nmax L eq e.index hi e.kept real h.1
    (event_cost G vs ns va ha nmax L eq C hc e em)
  exact ⟨q.1,h.2.trans q.2⟩

#print axioms event_index
#print axioms event_cost
#print axioms event_fields
#print axioms event_ordinary
end AFParamEvents

