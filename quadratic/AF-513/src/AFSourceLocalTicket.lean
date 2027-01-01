import AFSourceBatchLayout
namespace P2775Temporal.AFBridge

theorem local_ticket_input_eq (n:Nat) (xs:List SchedUnit) (es:List StageEvent)
    (e:StageEvent) (em:e∈es) (nd:(es.map StageEvent.index).Nodup) (t:Ticket)
    (act:activeTicket n xs [e] t=true) :
    e.index=t.2.2.1 ∧ ticketInput n xs [e] t=ticketInput n xs es t ∧ activeTicket n xs es t=true := by
  obtain ⟨z,zm,eq⟩:=active_has_event n xs [e] t act
  have ze:z=e:=List.mem_singleton.mp zm
  subst z
  have loc:=ticket_input_single n xs [e] t (by simp) e (by simp) eq
  have glob:=ticket_input_single n xs es t nd e em eq
  have h:ticketInput n xs [e] t=ticketInput n xs es t:=loc.trans glob.symm
  refine ⟨eq,h,?_⟩
  unfold activeTicket at act ⊢
  rw [←h]
  exact act

theorem local_actual_ticket_subset (n:Nat) (xs:List SchedUnit) (es:List StageEvent)
    (e:StageEvent) (em:e∈es) (nd:(es.map StageEvent.index).Nodup) (t:Ticket)
    (tm:t∈actualPropagateTickets n xs (activeTicket n xs [e])) :
    t∈actualPropagateTickets n xs (activeTicket n xs es) ∧
      ticketInput n xs [e] t=ticketInput n xs es t := by
  have ex:=(actual_propagate_iff n xs (activeTicket n xs [e]) t).mp tm
  have h:=local_ticket_input_eq n xs es e em nd t ex.2.2
  exact ⟨(actual_propagate_iff n xs (activeTicket n xs es) t).mpr ⟨ex.1,ex.2.1,h.2.2⟩,h.2.1⟩

theorem singleton_writes_global_subset (n:Nat) (xs:List SchedUnit) (es:List StageEvent)
    (e:StageEvent) (em:e∈es) (nd:(es.map StageEvent.index).Nodup)
    (geom:Ticket→TicketGeometry) (w:Bridge.Write)
    (wm:w∈computedWrites n xs [e] geom) :
    w∈computedWrites n xs es geom := by
  obtain ⟨t,tm,m⟩:=List.mem_flatMap.mp wm
  have q:=local_actual_ticket_subset n xs es e em nd t tm
  unfold ticketWrites at m
  rw [q.2] at m
  exact List.mem_flatMap.mpr ⟨t,q.1,m⟩

open Scan
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (layerRows)

theorem exact_source_events_nodup {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes)
    (L:AFSourceLayout.Layout) : ((exactSourceEvents G s A L).map StageEvent.index).Nodup := by
  have e:=(exact_event_fields T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
    (fun t=>geometryFromSlice t (layoutSlice L t)) 0 (trueSourceSites T.vertices.length L)
    (exactSourceInit G s A L) []).1
  change (exactSourceEvents G s A L).map StageEvent.index=_ at e
  rw [e]
  exact List.nodup_range'

theorem exact_source_singleton_batch_contract {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A)
    (ha:A s=true) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L)
    (t:Ticket) (tm:t∈actualPropagateTickets T.vertices.length (layoutSchedule T.vertices.length L)
       (activeTicket T.vertices.length (layoutSchedule T.vertices.length L) [e]))
    (rs:List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make (layoutSlice L t))
      (ticketBase (geometryFromSlice t (layoutSlice L t)).template (ticketInput T.vertices.length (layoutSchedule T.vertices.length L) [e] t)))
    (tail:List Layer) :
    let base:=ticketBase (geometryFromSlice t (layoutSlice L t)).template (ticketInput T.vertices.length (layoutSchedule T.vertices.length L) [e] t)
    Bridge.Arrays (Rows.assemble base rs) ∧ Bridge.Chain (Rows.assemble base rs) ∧
      Bridge.Layout (Rows.assemble base rs) (AFPhysicalBatch.site (layerRows (L.units.drop t.2.2.1)++tail)) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let es:=exactSourceEvents G s A L
  have h:=local_actual_ticket_subset n xs es e em (exact_source_events_nodup G s A L) t tm
  have ex:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp h.1
  dsimp only
  change rs∈Rows.calls (Rows.make (layoutSlice L t))
      (ticketBase (geometryFromSlice t (layoutSlice L t)).template (ticketInput n xs [e] t)) at rm
  rw [h.2] at rm
  change let base:=ticketBase (geometryFromSlice t (layoutSlice L t)).template (ticketInput n xs [e] t)
    Bridge.Arrays (Rows.assemble base rs) ∧ Bridge.Chain (Rows.assemble base rs) ∧
      Bridge.Layout (Rows.assemble base rs) (AFPhysicalBatch.site (layerRows (L.units.drop t.2.2.1)++tail))
  rw [h.2]
  exact exact_source_ticket_batch_contract G vs ns va ha nmax L eq t ex.1 ex.2.1 rs rm tail

#print axioms local_ticket_input_eq
#print axioms local_actual_ticket_subset
#print axioms singleton_writes_global_subset
#print axioms exact_source_events_nodup
#print axioms exact_source_singleton_batch_contract

end P2775Temporal.AFBridge