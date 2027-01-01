import AFCoreSpace
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

def selectorCells (cs:List SelectCharge) :=
  (cs.map fun c=>12*(c.rows+c.cols)).sum

theorem selector_cells_sum (cs:List SelectCharge):
    selectorCells cs=12*((cs.map SelectCharge.rows).sum+(cs.map SelectCharge.cols).sum) := by
  unfold selectorCells
  rw [map_sum_mul,map_sum_add]

theorem source_ordinary_scratch {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    selectorCells (sourceLeadCalls G s A L++sourceOrdinarySiteCalls G s A L)
      ≤600000000*(T.vertices.length+3)*(T.vertices.length+3) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
  let events:=exactSourceEvents G s A L
  let cs:=geometryCalls n xs events geometry
  let input:=(events.map fun e=>e.kept.length).sum
  let r:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
  let init:=(wholeFastLabels G s A).length
  let ord:=makeOrdinaryLedger n input r init
  let cc:=sourceLeadCalls G s A L++sourceOrdinarySiteCalls G s A L
  have q:=source_ordinary_calls_covered G vs va L eq nmax
  change (cc.map SelectCharge.rows).sum≤ord.rows ∧ (cc.map SelectCharge.cols).sum≤ord.curveColumns ∧ _ at q
  have w:=full_charge_exact_causal G vs ns va ha nmax L eq
  change entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)≤50000000*(n+3)*(n+3) at w
  have u:ord.probes≤mainCharge n xs wins ord (cs.flatMap TicketCall.calls):=by
    unfold mainCharge OrdinaryLoopLedger.bill;omega
  have v:ord.probes=37*ord.rows+25*ord.curveColumns:=rfl
  change selectorCells cc≤_
  rw [selector_cells_sum,Nat.mul_assoc] 
  rw [Nat.mul_assoc] at w
  change _≤600000000*((n+3)*(n+3))
  omega

theorem source_segment_scratch {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let es:=exactSourceEvents G s A L
    let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
    selectorCells ((geometryCalls n xs es geom).flatMap TicketCall.calls)≤3200000*(n+3)*(n+3) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let es:=exactSourceEvents G s A L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let cs:=geometryCalls n xs es geom
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  have tickets:cs.map TicketCall.ticket=actualPropagateTickets n xs (activeTicket n xs es) :=
    geometry_calls_exact n xs es geom
  have nd:(cs.map TicketCall.ticket).Nodup:=by rw [tickets];exact actual_propagate_nodup n xs _
  have sub:∀ c∈cs,c.ticket∈allTickets n xs:=by
    intro c cm
    have tt:c.ticket∈cs.map TicketCall.ticket:=List.mem_map.mpr ⟨c,cm,rfl⟩
    rw [tickets] at tt
    exact ((actual_propagate_iff n xs _ c.ticket).mp tt).1
  have co:∀ c∈cs,c.ok n wins:=exact_source_ticket_calls G vs ns va ha nmax L eq
  have q:=actual_ticket_calls n xs wins mass th len ulen win cs nd sub co
  have a:n*n≤(n+3)*(n+3):=Nat.mul_le_mul (by omega) (by omega)
  have b:n*(n+1)≤(n+3)*(n+3):=Nat.mul_le_mul (by omega) (by omega)
  have w:=q.1
  have v:=q.2.1
  change selectorCells (cs.flatMap TicketCall.calls)≤3200000*(n+3)*(n+3)
  rw [selector_cells_sum,Nat.mul_assoc]
  rw [Nat.mul_assoc] at w v
  omega

#print axioms selector_cells_sum
#print axioms source_ordinary_scratch
#print axioms source_segment_scratch
end P2775Temporal.AFBridge

