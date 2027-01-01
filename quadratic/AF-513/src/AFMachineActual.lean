import AFMachineHigh
namespace AFMachineActual
open AFMachineAudit AFMachineHigh
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

def baseAt (n:Nat) (L:AFSourceLayout.Layout) (e:StageEvent) (t:AFBridge.Ticket) :=
  ticketBase (geometryFromSlice t (layoutSlice L t)).template (ticketInput n (layoutSchedule n L) [e] t)

theorem source_column_bound {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L) (t:AFBridge.Ticket) (j:Nat)
    (jm:j<(baseAt T.vertices.length L e t).m) :
    let x:=(baseAt T.vertices.length L e t).f j
    0≤x.b ∧ x.b≤1000 ∧ 0≤x.c ∧ x.c≤48000000 := by
  let n:=T.vertices.length
  let input:=ticketInput n (layoutSchedule n L) [e] t
  let base:=baseAt n L e t
  change j<(segmentColumns input).length at jm
  let v:AFBridge.Label:=(segmentColumns input)[j]
  have vm:v∈input:=(segment_columns_mem input v).mp (List.getElem_mem jm)
  have all:=((exact_source_valid G vs ns va ha nmax L eq).2.2 e em).1
  have m: v∈e.kept:=(stage_ticket_label_facts n (layoutSchedule n L) e t all v vm).2.2.2
  have ca:=all v m
  have cost:=source_event_cost G vs ns va ha nmax L eq e em v m
  have mass:=layout_mass_1000 vs va nmax L eq
  have p:=prefix_weight_cap L mass e.index
  have val:=ca.1
  unfold Valid at val
  unfold sourceCostLimit at cost
  have h:base.f j=bridgeOfLabel v:=by simp [base,baseAt,ticketBase,input,v,List.getElem?_eq_getElem jm]
  change 0≤(base.f j).b ∧ (base.f j).b≤1000 ∧ 0≤(base.f j).c ∧ (base.f j).c≤48000000
  rw [h]
  change 0≤v.v.b ∧ v.v.b≤1000 ∧ 0≤v.c ∧ v.c≤48000000
  omega

theorem source_base_nonempty (n:Nat) (L:AFSourceLayout.Layout) (e:StageEvent) (t:AFBridge.Ticket)
    (tm:t∈actualPropagateTickets n (layoutSchedule n L) (activeTicket n (layoutSchedule n L) [e])) :
    0<(baseAt n L e t).m := by
  let input:=ticketInput n (layoutSchedule n L) [e] t
  have ac:activeTicket n (layoutSchedule n L) [e] t=true:=((actual_propagate_iff n (layoutSchedule n L) (activeTicket n (layoutSchedule n L) [e]) t).mp tm).2.2
  change (!input.isEmpty)=true at ac
  change 0<(segmentColumns input).length
  rw [segment_columns_length]
  cases z:input with
  | nil=>simp [z] at ac
  | cons h a=>simp

theorem actual_high_value_safe {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L) (t:AFBridge.Ticket)
    (tm:t∈actualPropagateTickets T.vertices.length (layoutSchedule T.vertices.length L) (activeTicket T.vertices.length (layoutSchedule T.vertices.length L) [e]))
    (rs:List Rows.Row) (rm:rs∈Rows.calls (Rows.make (layoutSlice L t)) (baseAt T.vertices.length L e t))
    (i j:Nat) (hi:i<rs.length) (hj:j<(baseAt T.vertices.length L e t).m) :
    let bat:=Rows.assemble (baseAt T.vertices.length L e t) rs
    let score:=Bridge.matrix bat i j
    (-100000000≤score ∧ score≤14000000000000000 ∧ I64 score) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let base:=baseAt n L e t
  let bat:=Rows.assemble base rs
  let rr:=Rows.make (layoutSlice L t)
  have ac: t∈allTickets n xs ∧ t.2.2.1+1<t.2.2.2 ∧ activeTicket n xs [e] t=true:=
    (actual_propagate_iff n xs (activeTicket n xs [e]) t).mp tm
  have localh:=Rows.local_of_slice (layout_slice_geom vs va nmax L eq t ac.1).1
  have rp:0<rr.R:=by change 0<t.2.2.2-t.2.2.1;omega
  have good:=layout_call_good vs va nmax L eq t ac.1 base rs rm rs[i] (List.getElem_mem hi)
  have m0:0<base.m:=source_base_nonempty n L e t tm
  have lastBound:=source_column_bound G vs ns va ha nmax L eq e em t (base.m-1) (by change base.m-1<base.m;omega)
  have u:=row_u_from_calls rr base lastBound.2.1 rs rm rs[i] (List.getElem_mem hi)
  have H:=actual_row_H rr base localh rp rs rm rs[i] (List.getElem_mem hi)
  have col:=source_column_bound G vs ns va ha nmax L eq e em t j hj
  have v:=value_interval good H u (base.f j) ⟨col.1,col.2.1⟩ ⟨col.2.2.1,col.2.2.2⟩
  have e0:Bridge.matrix bat i j=Bridge.value (Rows.req rs[i]) (base.f j):=by
    rw [Bridge.cell (b:=bat) (by exact hi) (by exact hj),Rows.ask_eq _ hi]
    rfl
  change -100000000≤Bridge.matrix bat i j ∧ Bridge.matrix bat i j≤14000000000000000 ∧ I64 (Bridge.matrix bat i j)
  rw [e0]
  exact v

#print axioms source_column_bound
#print axioms source_base_nonempty
#print axioms actual_high_value_safe
end AFMachineActual
