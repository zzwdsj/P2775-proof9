import AFParamEvents
namespace AFParamSound
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFMain AFProgress AFMainLocal AFPrice AFPricePhysical AFPhysicalBatch AFStageReady AFStageGeometry AFStageHighCover AFStageOrdinaryCover
open AFZeroSmall (LayerUnit layerRows beforeAt)
open AFPhysicalCorridor AFOrdinaryPhysical AFOrdinaryComplete AFSparse AFSparseSource AFKernelBridge
abbrev Lab:=P2775Temporal.AFBridge.Label

set_option maxHeartbeats 1000000 in
theorem event_output_real {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (C:Nat) (hc:C≤T.vertices.length) (e:StageEvent) (em:e∈AFParameterExecution.parameterEvents G s A C L)
    (hi:e.index<L.units.length)
    (real:∀ v∈e.kept,RealEntry T s A (beforeAt L.leading L.units e.index) (asEntry v)):
    ∀ z∈e.out,RealEntry T s A (beforeAt L.leading L.units (e.index+1)) (asEntry z):=by
  let N:=T.vertices.length
  let i:=e.index
  let a:=AFParameterGeometry.site N C L i
  let u:=L.units[i]
  let pre:=beforeAt L.leading L.units i
  let st:=exactSiteStation a e.kept
  have h:=AFParamEvents.event_fields G vs ns va ha nmax L eq C hc e em
  have ag:=AFParameterGeometry.site_good vs va L eq C i hi
  obtain ⟨J,r,H0,h0,mh,mt,eh,et,pref,fee0,tri0⟩:=source_unit_fields vs va L eq i hi
  change a.J=u.station.side.length at J
  change a.r=u.corridor.length at r
  change a.H=H u.corridor at H0
  change a.h0=(u.station.realHole.toNat:Int) at h0
  change a.pref=prefixFee u.station at pref
  change a.fee=chainFee u.corridor at fee0
  change a.tri=AFPhysicalCorridor.tri at tri0
  have ur:=L.unitsReal u (List.getElem_mem hi)
  have streal:∀ z∈st,RealEntry T s A (pre++[u.station]) (asEntry z):=by
    intro z zm
    change z∈stationAfter e.kept a.h0 a.J a.midHoles a.midTasks a.pref (exactOrdinaryRule a.pref) at zm
    rw [h0,J,pref] at zm
    exact station_after_real u.station e.kept a.midHoles a.midTasks C a.P _ h.1 (AFReadyDispatch.unit_sta ur) ag.2.2.2.1 ag.2.2.2.2.1 real z zm
  have stcap:=site_station_good C a e.kept (exactOrdinaryRule a.pref) ag h.1
  intro z zm
  rw [h.2] at zm
  unfold exactSiteAfter at zm
  by_cases null:u.corridor=[]
  · have rz:a.r=0:=by rw [r,null];rfl
    rw [if_pos rz] at zm
    have rr:=streal z zm
    have p:=actual_unit_prefix L i hi
    change pre++u.rows=beforeAt L.leading L.units (i+1) at p
    rw [←p]
    simpa [LayerUnit.rows,null] using rr
  · have rz:a.r≠0:=by rw [r];exact fun q=>null (List.length_eq_zero_iff.mp q)
    rw [if_neg rz] at zm
    change z∈corridorAfter st a.r a.H a.endHoles a.endTasks a.fee a.tri (exactOrdinaryRule a.tri) at zm
    rw [r,H0,fee0,tri0] at zm
    have cp:inputCap C (a.P+a.J+3) st:=stcap.2
    have rr:=corridor_after_real st a.endHoles a.endTasks C (a.P+a.J+3) _ cp ag.2.2.2.2.2.1 ag.2.2.2.2.2.2 (AFReadyDispatch.unit_ord ur) streal z zm
    have p:=actual_unit_prefix L i hi
    change pre++u.rows=beforeAt L.leading L.units (i+1) at p
    rw [←p]
    simpa [LayerUnit.rows,List.append_assoc] using rr

#print axioms event_output_real
end AFParamSound

