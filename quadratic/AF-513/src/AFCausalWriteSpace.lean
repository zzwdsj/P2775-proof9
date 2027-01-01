import AFGlobalSound
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

def eventTickets (n:Nat) (xs:List SchedUnit) (e:StageEvent) :=
  actualPropagateTickets n xs (activeTicket n xs [e])

def causalTickets (n:Nat) (xs:List SchedUnit) (es:List StageEvent) :=
  es.flatMap (eventTickets n xs)

theorem event_ticket_start (n:Nat) (xs:List SchedUnit) (e:StageEvent) (t:Ticket)
    (tm:t∈eventTickets n xs e) : t.2.2.1=e.index := by
  have act:=((actual_propagate_iff n xs _ t).mp tm).2.2
  obtain ⟨z,zm,h⟩:=active_has_event n xs [e] t act
  have ze:z=e:=List.mem_singleton.mp zm
  subst z
  exact h.symm

theorem causal_ticket_nodup (n:Nat) (xs:List SchedUnit) (es:List StageEvent)
    (nd:(es.map StageEvent.index).Nodup) : (causalTickets n xs es).Nodup := by
  induction es with
  | nil=>simp [causalTickets]
  | cons e es ih=>
    have h:=List.nodup_cons.mp (show (e.index::es.map StageEvent.index).Nodup from nd)
    change (eventTickets n xs e++causalTickets n xs es).Nodup
    unfold List.Nodup
    apply List.pairwise_append.mpr
    refine ⟨actual_propagate_nodup n xs _,ih h.2,?_⟩
    intro a am b bm neq
    subst b
    obtain ⟨f,fm,bm⟩:=List.mem_flatMap.mp bm
    have fe:e.index=f.index:=(event_ticket_start n xs e a am).symm.trans (event_ticket_start n xs f a bm)
    exact h.1 (List.mem_map.mpr ⟨f,fm,fe.symm⟩)

theorem causal_ticket_subset (n:Nat) (xs:List SchedUnit) (es:List StageEvent) (t:Ticket)
    (tm:t∈causalTickets n xs es) : t∈allTickets n xs := by
  obtain ⟨e,em,tm⟩:=List.mem_flatMap.mp tm
  exact ((actual_propagate_iff n xs _ t).mp tm).1

theorem actual_event_ticket_writes_bound {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L)
    (t:Ticket) (tm:t∈eventTickets T.vertices.length (layoutSchedule T.vertices.length L) e) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
    (ticketWrites n xs [e] geom t).length≤16*ticketRows n (layoutWins L) t := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let es:=exactSourceEvents G s A L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let g:=geom t
  let base:=ticketBase g.template (ticketInput n xs es t)
  have loc:=local_actual_ticket_subset n xs es e em (exact_source_events_nodup G s A L) t tm
  have ext:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp loc.1
  have wc:∀ rs∈Rows.calls (Rows.make g.slice) base,(Bridge.writes (Rows.assemble base rs)).length≤16*rs.length:=by
    intro rs rm
    have h:=exact_source_ticket_batch_contract G vs ns va ha nmax L eq t ext.1 ext.2.1 rs rm [L.terminal]
    exact (Bridge.batchRows_ok h.1).2.2.1
  have wt:=map_sum_mono (Rows.calls (Rows.make g.slice) base) (fun rs=>(Bridge.writes (Rows.assemble base rs)).length)
    (fun rs=>16*rs.length) wc
  rw [map_sum_mul] at wt
  have go:ticketCallFrom n xs es geom t∈geometryCalls n xs es geom:=List.mem_map.mpr ⟨t,loc.1,rfl⟩
  have cr:=exact_source_ticket_calls G vs ns va ha nmax L eq _ go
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

theorem source_causal_total_writes {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    (exactSourceFinalPair G s A L).2.length≤14528*T.vertices.length*T.vertices.length := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let es:=exactSourceEvents G s A L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  have cap:=all_ticket_rows n xs wins mass th len ulen win
  have tc:=nodup_weight_subset (causalTickets n xs es) (allTickets n xs) (ticketRows n wins)
    (causal_ticket_nodup n xs es (exact_source_events_nodup G s A L))
    (fun t tm=>causal_ticket_subset n xs es t tm)
  have e:∀ a∈es,(computedWrites n xs [a] geom).length≤16*(((eventTickets n xs a).map (ticketRows n wins)).sum):=by
    intro a am
    unfold computedWrites
    rw [List.length_flatMap]
    have h:=map_sum_mono (eventTickets n xs a) (fun t=>(ticketWrites n xs [a] geom t).length)
      (fun t=>16*ticketRows n wins t) (fun t tm=>actual_event_ticket_writes_bound G vs ns va ha nmax L eq a am t tm)
    rw [map_sum_mul] at h
    exact h
  have sum:=map_sum_mono es (fun a=>(computedWrites n xs [a] geom).length)
    (fun a=>16*(((eventTickets n xs a).map (ticketRows n wins)).sum)) e
  rw [map_sum_mul] at sum
  have whole:=sum_flat_map_nat es (eventTickets n xs) (ticketRows n wins)
  change ((causalTickets n xs es).map (ticketRows n wins)).sum=_ at whole
  rw [←whole] at sum
  unfold exactSourceFinalPair
  rw [causal_final_writes]
  simp only [List.nil_append,List.length_flatMap]
  change ((es.map fun e=>(computedWrites n xs [e] geom).length).sum)≤14528*n*n
  rw [Nat.mul_assoc] at cap ⊢
  omega

#print axioms event_ticket_start
#print axioms causal_ticket_nodup
#print axioms causal_ticket_subset
#print axioms actual_event_ticket_writes_bound
#print axioms source_causal_total_writes
end P2775Temporal.AFBridge