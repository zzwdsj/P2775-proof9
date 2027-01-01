import AFParamTotal
import AFCausalWriteSpace
namespace AFParamPeakWrites
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
set_option maxHeartbeats 1800000 in
theorem event_ticket_writes {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length)
    (e:StageEvent) (em:e∈AFParameterExecution.parameterEvents G s A C L)
    (t:AFBridge.Ticket) (tm:t∈eventTickets C (layoutSchedule T.vertices.length L) e) :
    let xs:=layoutSchedule T.vertices.length L
    (ticketWrites C xs [e] (AFParameterGeometry.geometry C L) t).length≤16*ticketRows C (layoutWins L) t := by
  let n:=C
  let xs:=layoutSchedule T.vertices.length L
  let es:=AFParameterExecution.parameterEvents G s A C L
  let geom:=AFParameterGeometry.geometry C L
  let g:=geom t
  let base:=ticketBase g.template (ticketInput n xs es t)
  have ef:(es.map StageEvent.index)=List.range' 0 (AFParameterGeometry.sites T.vertices.length C L).length:=
    (exact_event_fields n xs (layoutWins L) geom 0 (AFParameterGeometry.sites T.vertices.length C L) (AFParameterStart.init G s A C L) []).1
  have nd:(es.map StageEvent.index).Nodup:=by rw [ef];exact List.nodup_range'
  have loc:=local_actual_ticket_subset n xs es e em nd t tm
  have ext:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp loc.1
  have v:=AFParameterExecution.parameter_source_valid G vs ns va ha nmax C hc L eq
  have good:∀ u∈ticketInput n xs es t,key u.v=(t.2.1:Int) ∧ Bridge.Word u.c:=by
    intro u um
    have k:=(ticket_input_high n xs es t u um).2.2.2
    obtain ⟨z,zm,_,m,_⟩:=(ticket_input_member n xs es t u).mp um
    exact ⟨k,(v.2.2 z zm).2.2.2.1 u m⟩
  have col:Rows.Columns base:=base_columns g.template (ticketInput n xs es t) t.2.1 rfl good
  have ok:Rows.SliceOK g.slice:=AFParamHighRows.ok vs va nmax L eq C t ext.1
  have wc:∀ rs∈Rows.calls (Rows.make g.slice) base,(Bridge.writes (Rows.assemble base rs)).length≤16*rs.length:=by
    intro rs rm
    have q:=Rows.slice_arrays ok col rm
    exact (Bridge.batchRows_ok q.1).2.2.1
  have wt:=map_sum_mono (Rows.calls (Rows.make g.slice) base) (fun rs=>(Bridge.writes (Rows.assemble base rs)).length)
    (fun rs=>16*rs.length) wc
  rw [map_sum_mul] at wt
  have go:ticketCallFrom n xs es geom t∈geometryCalls n xs es geom:=List.mem_map.mpr ⟨t,loc.1,rfl⟩
  have cr:=AFParameterExecution.parameter_source_ticket_calls G vs ns va ha nmax C hc L eq _ go
  have row:(ticketCallFrom n xs es geom t).rows=((Rows.calls (Rows.make g.slice) base).map List.length).sum:=by
    unfold ticketCallFrom realTicketCall TicketCall.rows
    simp [realSelectCharge,Rows.assemble,List.map_map,Function.comp_def,g,base]
  change (ticketWrites n xs [e] geom t).length≤16*ticketRows n (layoutWins L) t
  unfold ticketWrites
  rw [loc.2,List.length_flatMap]
  change (((Rows.calls (Rows.make g.slice) base).map fun rs=>(Bridge.writes (Rows.assemble base rs)).length).sum)≤_
  rw [←row] at wt
  have b:=cr.1
  change (ticketCallFrom n xs es geom t).rows≤ticketRows n (layoutWins L) t at b
  omega

set_option maxHeartbeats 1800000 in
theorem total_writes {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length) :
    (AFParamFinal.finalPair G s A C L).2.length≤14528*T.vertices.length*C := by
  let N:=T.vertices.length
  let n:=C
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let es:=AFParameterExecution.parameterEvents G s A C L
  let geom:=AFParameterGeometry.geometry C L
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  have cap:=AFParamRows.ticket_rows_parameter N C xs wins hc mass th len ulen win
  have ef:(es.map StageEvent.index)=List.range' 0 (AFParameterGeometry.sites N C L).length:=
    (exact_event_fields n xs wins geom 0 (AFParameterGeometry.sites N C L) (AFParameterStart.init G s A C L) []).1
  have nd:(es.map StageEvent.index).Nodup:=by rw [ef];exact List.nodup_range'
  have tc:=nodup_weight_subset (causalTickets n xs es) (allTickets n xs) (ticketRows n wins)
    (causal_ticket_nodup n xs es nd)
    (fun t tm=>causal_ticket_subset n xs es t tm)
  have e:∀ a∈es,(computedWrites n xs [a] geom).length≤16*(((eventTickets n xs a).map (ticketRows n wins)).sum):=by
    intro a am
    unfold computedWrites
    rw [List.length_flatMap]
    have h:=map_sum_mono (eventTickets n xs a) (fun t=>(ticketWrites n xs [a] geom t).length)
      (fun t=>16*ticketRows n wins t) (fun t tm=>event_ticket_writes G vs ns va ha nmax L eq C hc a am t tm)
    rw [map_sum_mul] at h
    exact h
  have sum:=map_sum_mono es (fun a=>(computedWrites n xs [a] geom).length)
    (fun a=>16*(((eventTickets n xs a).map (ticketRows n wins)).sum)) e
  rw [map_sum_mul] at sum
  have whole:=sum_flat_map_nat es (eventTickets n xs) (ticketRows n wins)
  change ((causalTickets n xs es).map (ticketRows n wins)).sum=_ at whole
  rw [←whole] at sum
  rw [(AFParamFinish.final_fields G s A C L).2,List.length_flatMap]
  change ((es.map fun e=>(computedWrites n xs [e] geom).length).sum)≤14528*N*C
  rw [Nat.mul_assoc] at cap ⊢
  change ((allTickets n xs).map (ticketRows n wins)).sum≤908*(N*C) at cap
  omega
#print axioms event_ticket_writes
#print axioms total_writes
end AFParamPeakWrites

