import AFParamBranches
namespace AFParamTicket
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFVirtualPhysical AFPhysicalBatch AFHighActual AFStageTicket AFStageGeometry
open AFMainLocal (asEntry)
open AFZeroSmall (LayerUnit layerRows layerWeight thresholdAt)
theorem ticket_base_ready {T:RootedTree} {s:Nat} {A:Holes}
    (C:Nat) (L:AFSourceLayout.Layout) (e:StageEvent) (t:P2775Temporal.AFBridge.Ticket)
    (ti:t.2.2.1=e.index)
    (valid:∀ v∈e.kept,Valid v.v)
    (word:∀ v∈e.kept,Bridge.Word v.c)
    (nonneg:∀ v∈e.kept,0≤v.c)
    (real:∀ v∈e.kept,RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units e.index) (asEntry v)):
    let ns:=T.vertices.length
    let sched:=layoutSchedule ns L
    let inp:=ticketInput C sched [e] t
    let base:=ticketBase (AFParameterGeometry.geometry C L t).template inp
    Rows.Columns base∧(∀ x∈entries base,InputOK base.park.k x)∧
      ∀ j,j<base.m→RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units t.2.2.1) (entry (base.f j)):=by
  let ns:=T.vertices.length
  let sched:=layoutSchedule ns L
  let inp:=ticketInput C sched [e] t
  let base:=ticketBase (AFParameterGeometry.geometry C L t).template inp
  have hkept:∀ v∈inp,v∈e.kept:=by
    intro v hv
    obtain ⟨e',hm,_,h,_⟩:=(ticket_input_member C sched [e] t v).mp hv
    simp at hm
    rwa [←hm]
  have hfix:(AFParameterGeometry.geometry C L t).template.park.k=(t.2.1:Int):=rfl
  have cols:Rows.Columns base:=base_columns _ inp _ hfix (fun v vm=>⟨(ticket_input_high C sched [e] t v vm).2.2.2,word v (hkept v vm)⟩)
  refine ⟨cols,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    obtain ⟨v,vm,he⟩:=ticketColumn (List.mem_range.mp hj)
    change InputOK base.park.k (entry (base.f j))
    rw [he]
    obtain ⟨ha,hl,hb,hk⟩:=ticket_input_high C sched [e] t v vm
    have hk':AFFixed.stock (asEntry v).state=base.park.k:=hk
    refine ⟨valid v (hkept v vm),hk',ha,?_,nonneg v (hkept v vm)⟩
    change v.v.a≤base.park.k-1
    change v.v.a+v.v.l=base.park.k at hk'
    omega
  · intro j hj
    obtain ⟨v,vm,he⟩:=ticketColumn hj
    change RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units t.2.2.1) (entry (base.f j))
    rw [he,ti]
    exact real v (hkept v vm)


theorem ticket_high_range (n C:Nat) (hc:C≤n) (L:AFSourceLayout.Layout) (t:AFBridge.Ticket)
    (tm:t∈allTickets C (layoutSchedule n L)) (non:t.2.2.1+1<t.2.2.2):
    8≤t.2.2.1 ∧ ∀ j,t.2.2.1≤j→j<t.2.2.2→thresholdAt n L.units j<(t.2.1:Int):=by
  let xs:=layoutSchedule n L
  have maps:=layout_schedule_maps n L
  have actual:xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w):=by rw [maps.1];exact maps.2.1
  obtain ⟨K,km,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨b,bm,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨k,kk,rfl⟩:=List.mem_map.mp tm
  have kp:1≤K ∧ K≤C:=(scale_props C).1 K km
  have kb:K≤k := (inventory_in_span C K k kp.1 kp.2).mp kk |>.1
  have B:K≤budget C K := (budget_spec C K kp.2 kp.1).2.1
  have bl:=partition_bounds (schedule_partition B xs).1 b bm
  change b.first+1<b.last at non
  have all:∀ j,b.first≤j→j<b.last→8≤j ∧ thresholdAt n L.units j<(k:Int):=by
    intro j lo hi
    have jcap:j<xs.length:=by omega
    let u:=xs[j]'jcap
    have rd:xs[j]?=some u:=List.getElem?_eq_getElem jcap
    have rr:=nonsingleton_regular K (budget C K) xs b bm non j u lo hi rd
    have light:=nonsingleton_light n K (budget C K) k xs actual (by omega) kb b bm non j u lo hi rd
    have jcap':j<L.units.length:=by simpa [xs,layout_schedule_length] using jcap
    have exactT:=actual_threshold_exact n L j u jcap' rd
    exact ⟨light.1,by rw [←exactT];omega⟩
  exact ⟨(all b.first (by omega) (by omega)).1,fun j lo hi=>(all j lo hi).2⟩

#print axioms ticket_base_ready
#print axioms ticket_high_range
end AFParamTicket

