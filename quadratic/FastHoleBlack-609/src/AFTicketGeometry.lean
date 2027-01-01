import AFActiveTickets
namespace P2775Temporal.AFBridge

-- The model uses actual per-ticket shared row geometry and parking arrays,
-- not arbitrary requests or charge objects.
structure TicketGeometry where
  slice : Rows.Slice
  template : Bridge.Batch

def TicketGeometry.good (n : Nat) (wins : List Nat) (t : Ticket) (g : TicketGeometry) : Prop :=
  Rows.SliceOK g.slice ∧
  g.slice.R=t.2.2.2-t.2.2.1 ∧
  g.slice.holes g.slice.R≤(n:Int) ∧
  g.template.park.k=(t.2.1:Int) ∧
  g.template.l=t.2.2.1 ∧
  ∀ i,1≤i→i<g.slice.R→
    (Rows.win (Rows.make g.slice) i).length=wins.getD (t.2.2.1+i) 0

theorem local_window_list (wins : List Nat) (t : Ticket) (g : TicketGeometry) (n : Nat)
    (h:g.good n wins t) (lim:t.2.2.2≤wins.length) :
    ((List.range' 1 ((Rows.make g.slice).R-1)).map fun i=>(Rows.win (Rows.make g.slice) i).length) =
      (wins.take t.2.2.2).drop (t.2.2.1+1) := by
  have e: (Rows.make g.slice).R=t.2.2.2-t.2.2.1 := h.2.1
  apply List.ext_getElem?
  intro j
  by_cases hj:j<(Rows.make g.slice).R-1
  · rw [List.getElem?_map,List.getElem?_range' hj,List.getElem?_drop,List.getElem?_take]
    have a:1+j<(Rows.make g.slice).R := by omega
    have b:t.2.2.1+1+j<t.2.2.2 := by omega
    have c:t.2.2.1+1+j<wins.length := by omega
    simp only [Nat.one_mul,Option.map_some,if_pos b]
    have d:=h.2.2.2.2.2 (1+j) (by omega) a
    rw [Nat.add_assoc,List.getElem?_eq_getElem (by omega : t.2.2.1+(1+j)<wins.length)]
    simpa [List.getD,List.getElem?_eq_getElem (by omega : t.2.2.1+(1+j)<wins.length)] using d
  · rw [List.getElem?_map]
    have m:(List.range' 1 ((Rows.make g.slice).R-1))[j]?=none := List.getElem?_eq_none (by simpa using hj)
    rw [m]
    rw [List.getElem?_drop,List.getElem?_take]
    have b:¬ t.2.2.1+1+j<t.2.2.2 := by omega
    simp [b]

def ticketCallFrom (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (geometry : Ticket→TicketGeometry) (t : Ticket) :=
  realTicketCall t (Rows.make (geometry t).slice) (ticketBase (geometry t).template (ticketInput n xs es t))

def geometryCalls (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (geometry : Ticket→TicketGeometry) :=
  (actualPropagateTickets n xs (activeTicket n xs es)).map (ticketCallFrom n xs es geometry)

theorem geometry_calls_exact (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (geometry : Ticket→TicketGeometry) :
    (geometryCalls n xs es geometry).map TicketCall.ticket=actualPropagateTickets n xs (activeTicket n xs es) := by
  simp [geometryCalls,List.map_map,Function.comp_def,ticketCallFrom,realTicketCall]

theorem geometry_call_ok (n : Nat) (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (es : List StageEvent) (geometry : Ticket→TicketGeometry) (t : Ticket)
    (tm:t∈allTickets n xs)
    (h:(geometry t).good n wins t)
    (inp:∀ v∈ticketInput n xs es t,Valid v.v ∧ key v.v=(t.2.1:Int) ∧ v.v.b≤(n:Int))
    (cap:(ticketInput n xs es t).length≤9*(n+1))
    (word:∀ v∈ticketInput n xs es t,Bridge.Word v.c) :
    (ticketCallFrom n xs es geometry t).ok n wins := by
  let g:=geometry t
  let base:=ticketBase g.template (ticketInput n xs es t)
  have good:Rows.SliceOK g.slice:=h.1
  have c:=base_columns g.template (ticketInput n xs es t) t.2.1 h.2.2.2.1
    (fun v vm=>⟨(inp v vm).2.1,word v vm⟩)
  have tc:=ticket_first_bound n xs t tm
  have wlist:=local_window_list wins t g n h (by omega)
  have wbound:=interior_window_bound wins t.2.2.1 t.2.2.2 tc.1
  have wc:=congrArg List.sum wlist
  have ccap:base.m≤9*(n+1) := by
    change (segmentColumns (ticketInput n xs es t)).length≤_
    rw [segment_columns_length]
    exact cap
  exact actual_segment_ticket_ok n wins t (Rows.make g.slice) base (Rows.local_of_slice good) c tc.1 h.2.1 h.2.2.1 ccap (by omega)

#print axioms local_window_list
#print axioms geometry_calls_exact
#print axioms geometry_call_ok

open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

theorem full_charge_actual_tickets (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (n : Nat) (ne:n=T.vertices.length)
    (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen:xs.length≤n) (win:wins.sum≤6*n) (pos:∀ u∈xs,1≤u.w)
    (actual:xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (as : List SiteArgs) (qs : List (List Label)) (h:SiteSchedule n xs wins len 0 as qs)
    (r H holes tasks : Nat) (hr:H≤r) (hn:holes≤n) (tn:tasks≤n)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule) (bound:selectorBound sel)
    (geometry : Ticket→TicketGeometry)
    (geom:∀ t∈allTickets n xs,(geometry t).good n wins t)
    (word:∀ e∈runSites n xs wins sel 0 as qs (initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel),
      ∀ v∈e.kept,Bridge.Word v.c) :
    let f:=initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel
    let events:=runSites n xs wins sel 0 as qs f
    let cs:=geometryCalls n xs events geometry
    let input:=(events.map fun e=>e.kept.length).sum
    let rows:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)≤50000000*(n+3)*(n+3) := by
  let f:=initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel
  let es:=runSites n xs wins sel 0 as qs f
  let cs:=geometryCalls n xs es geometry
  have cap:trimCap n f := (initial_after_bounds G vs va n ne r H holes tasks hr hn tn fee pref sel bound).1
  have co:∀ c∈cs,c.ok n wins := by
    intro c cm
    obtain ⟨t,tm,rfl⟩:=List.mem_map.mp cm
    have ex:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp tm
    have a:=all_active_bounds n xs wins len sel as qs h f cap actual t ex.2.2
    refine geometry_call_ok n xs wins len es geometry t ex.1 (geom t ex.1) a.2.1 a.2.2 ?_
    intro v vm
    obtain ⟨e,em,_,m,_⟩:=(ticket_input_member n xs es t v).mp vm
    exact word e em v m
  exact full_charge_actual_stages G vs ns va ha n ne xs wins len mass th ulen win pos
    as qs h r H holes tasks hr hn tn fee pref sel bound cs (activeTicket n xs es)
    (geometry_calls_exact n xs es geometry) co

#print axioms full_charge_actual_tickets

end P2775Temporal.AFBridge