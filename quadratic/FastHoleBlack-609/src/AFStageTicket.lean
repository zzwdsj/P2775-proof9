import AFSourceVirtualDispatch
import AFSourceLocalTicket
namespace AFStageTicket
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFVirtualPhysical AFPhysicalBatch AFHighActual
open AFMainLocal (asEntry)

theorem stage_ticket_active (n:Nat) (xs:List SchedUnit) (e:StageEvent) (v:P2775Temporal.AFBridge.Label)
    (hi:e.index<xs.length) (hv:v∈e.kept) (valid:Valid v.v) (kcap:key v.v≤(n:Int))
    (eligible:segmentEligible n xs e.index v=true):
    ∃ t∈actualPropagateTickets n xs (activeTicket n xs [e]),
      t.2.1=(key v.v).toNat∧t.2.2.1=e.index∧t.2.2.2=stageEnd n xs e.index v∧v∈ticketInput n xs [e] t:=by
  obtain ⟨t,tm,tk,ti,te,non⟩:=eligible_ticket n xs e.index v hi valid kcap eligible
  have kn:0≤key v.v:=by unfold key;have :=valid.1;have :=valid.2.1;omega
  have cast:(t.2.1:Int)=key v.v:=by rw [tk];exact Int.toNat_of_nonneg kn
  have hf:ticketFilter n xs t e v=true:=by
    simp [ticketFilter,eligible,cast,te]
  have inp:v∈ticketInput n xs [e] t:=(ticket_input_member n xs [e] t v).mpr ⟨e,by simp,ti.symm,hv,hf⟩
  have active:activeTicket n xs [e] t=true:=by
    unfold activeTicket
    cases he:ticketInput n xs [e] t with
    | nil=>simp [he] at inp
    | cons x rest=>simp [he]
  exact ⟨t,(actual_propagate_iff n xs _ t).mpr ⟨tm,non,active⟩,tk,ti,te,inp⟩

theorem ticketColumn {template:Bridge.Batch} {input:List P2775Temporal.AFBridge.Label} {j:Nat}
    (hj:j<(ticketBase template input).m):
    ∃ v∈input,entry ((ticketBase template input).f j)=asEntry v:=by
  have h:j<(segmentColumns input).length:=hj
  let v:P2775Temporal.AFBridge.Label:=(segmentColumns input)[j]
  refine ⟨v,(segment_columns_mem _ _).mp (List.getElem_mem h),?_⟩
  simp [ticketBase,List.getElem?_eq_getElem h,v,entry,bridgeOfLabel,asEntry]

theorem ticketColumn_exists {template:Bridge.Batch} {input:List P2775Temporal.AFBridge.Label} {v:P2775Temporal.AFBridge.Label}
    (hv:v∈input):∃ j,j<(ticketBase template input).m∧entry ((ticketBase template input).f j)=asEntry v:=by
  obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp ((segment_columns_mem input v).mpr hv)
  refine ⟨j,hj,?_⟩
  simp [ticketBase,List.getElem?_eq_getElem hj,he,entry,bridgeOfLabel,asEntry]

theorem ticket_base_ready {T:RootedTree} {s:Nat} {A:Holes}
    (L:AFSourceLayout.Layout) (e:StageEvent) (t:P2775Temporal.AFBridge.Ticket)
    (ti:t.2.2.1=e.index)
    (valid:∀ v∈e.kept,Valid v.v)
    (word:∀ v∈e.kept,Bridge.Word v.c)
    (nonneg:∀ v∈e.kept,0≤v.c)
    (real:∀ v∈e.kept,RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units e.index) (asEntry v)):
    let ns:=T.vertices.length
    let sched:=layoutSchedule ns L
    let inp:=ticketInput ns sched [e] t
    let base:=ticketBase (geometryFromSlice t (layoutSlice L t)).template inp
    Rows.Columns base∧(∀ x∈entries base,InputOK base.park.k x)∧
      ∀ j,j<base.m→RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units t.2.2.1) (entry (base.f j)):=by
  let ns:=T.vertices.length
  let sched:=layoutSchedule ns L
  let inp:=ticketInput ns sched [e] t
  let base:=ticketBase (geometryFromSlice t (layoutSlice L t)).template inp
  have hkept:∀ v∈inp,v∈e.kept:=by
    intro v hv
    obtain ⟨e',hm,_,h,_⟩:=(ticket_input_member ns sched [e] t v).mp hv
    simp at hm
    rwa [←hm]
  have hfix:(geometryFromSlice t (layoutSlice L t)).template.park.k=(t.2.1:Int):=rfl
  have cols:Rows.Columns base:=base_columns _ inp _ hfix (fun v vm=>⟨(ticket_input_high ns sched [e] t v vm).2.2.2,word v (hkept v vm)⟩)
  refine ⟨cols,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    obtain ⟨v,vm,he⟩:=ticketColumn (List.mem_range.mp hj)
    change InputOK base.park.k (entry (base.f j))
    rw [he]
    obtain ⟨ha,hl,hb,hk⟩:=ticket_input_high ns sched [e] t v vm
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

theorem active_write_mem (n:Nat) (xs:List SchedUnit) (e:StageEvent) (geometry:P2775Temporal.AFBridge.Ticket→TicketGeometry) (t:P2775Temporal.AFBridge.Ticket)
    (tm:t∈actualPropagateTickets n xs (activeTicket n xs [e])) {qs:List Rows.Row}
    (qm:qs∈Rows.calls (Rows.make (geometry t).slice) (ticketBase (geometry t).template (ticketInput n xs [e] t)))
    {z:Bridge.Write}
    (zm:z∈Bridge.writes (Rows.assemble (ticketBase (geometry t).template (ticketInput n xs [e] t)) qs)):
    z∈computedWrites n xs [e] geometry:=by
  exact List.mem_flatMap.mpr ⟨t,tm,List.mem_flatMap.mpr ⟨qs,qm,zm⟩⟩
#print axioms stage_ticket_active
#print axioms ticketColumn
#print axioms ticketColumn_exists
#print axioms ticket_base_ready
#print axioms active_write_mem
end AFStageTicket
