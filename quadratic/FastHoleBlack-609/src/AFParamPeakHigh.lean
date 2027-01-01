import AFParamPeakOrdinary
import AFParamPeakTicket
namespace AFParamPeakHigh
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
variable {T:RootedTree}
def highCalls (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):=
  (geometryCalls C (layoutSchedule T.vertices.length L)
    (AFParameterExecution.parameterEvents G s A C L) (AFParameterGeometry.geometry C L)).flatMap TicketCall.calls

theorem scratch (G:Scan.Adj T) {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (C:Nat) (hc:C≤T.vertices.length)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    selectorCells (highCalls G s A C L)≤3200000*((T.vertices.length+1)*(C+1)):=by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let es:=AFParameterExecution.parameterEvents G s A C L
  let geom:=AFParameterGeometry.geometry C L
  let cs:=geometryCalls C xs es geom
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  have tickets:cs.map TicketCall.ticket=actualPropagateTickets C xs (activeTicket C xs es):=geometry_calls_exact C xs es geom
  have nd:(cs.map TicketCall.ticket).Nodup:=by rw [tickets];exact actual_propagate_nodup C xs _
  have sub:∀ c∈cs,c.ticket∈allTickets C xs:=by
    intro c cm
    have e:c.ticket∈cs.map TicketCall.ticket:=List.mem_map.mpr ⟨c,cm,rfl⟩
    rw [tickets] at e
    exact ((actual_propagate_iff C xs _ c.ticket).mp e).1
  have co:∀ c∈cs,c.ok C wins:=AFParameterExecution.parameter_source_ticket_calls G vs ns va ha nmax C hc L eq
  have ⟨sr,sc,sok⟩:=AFParamCharge.actual_ticket_parameter N C xs wins hc mass th len ulen win cs nd sub co
  have a:N*C≤(N+1)*(C+1):=Nat.mul_le_mul (by omega) (by omega)
  have b:N*(C+1)≤(N+1)*(C+1):=Nat.mul_le_mul_right _ (by omega)
  change selectorCells (cs.flatMap TicketCall.calls)≤3200000*((N+1)*(C+1))
  rw [selector_cells_sum,Nat.mul_assoc] at *
  omega

def ticketWorkspace (L:AFSourceLayout.Layout) (t:AFBridge.Ticket):Nat:=
  let S:=layoutSlice L t
  blockTapeCells (Rows.make S)+parkingSequenceCells t S+(sliceGaps S).sum+2*(S.R+1)+t.2.1+100*(S.N+1)

theorem ticket_workspace {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (C:Nat) (hc:C≤T.vertices.length) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (t:AFBridge.Ticket) (tm:t∈allTickets C (layoutSchedule T.vertices.length L)) (non:t.2.2.1+1<t.2.2.2):
    ticketWorkspace L t≤120*((T.vertices.length+3)*(C+3)):=by
  let N:=T.vertices.length
  let S:=layoutSlice L t
  have h:=AFParamPeakTicket.actual_tape vs va nmax L eq C t tm
  have ⟨park,gaps,rc,kc⟩:=AFParamPeakTicket.actual_parking vs va nmax L eq C hc t tm non
  have m:=AFParamPeakTicket.slice_mass vs va nmax L eq C t tm
  change blockTapeCells (Rows.make S)≤(C+1)*(3*N+4) at h
  change parkingSequenceCells t S≤2*C+2*N at park
  change (sliceGaps S).sum≤N at gaps
  change S.R≤C at rc
  change Rows.mass (Rows.stations S) S.N≤N ∧ S.pos S.N≤N ∧ S.N≤N at m
  have h1:(C+1)*(3*N+4)≤4*((N+3)*(C+3)):=by
    calc _≤(C+3)*(4*(N+3)):=Nat.mul_le_mul (by omega) (by omega)
         _= _:=by ac_rfl
  have hu:N+3≤(N+3)*(C+3):=by
    have p:=Nat.mul_le_mul_left (N+3) (show 1≤C+3 by omega);simpa using p
  unfold ticketWorkspace
  change blockTapeCells (Rows.make S)+parkingSequenceCells t S+(sliceGaps S).sum+2*(S.R+1)+t.2.1+100*(S.N+1)≤120*((N+3)*(C+3))
  change C≤N at hc
  omega
#print axioms scratch
#print axioms ticket_workspace
end AFParamPeakHigh

