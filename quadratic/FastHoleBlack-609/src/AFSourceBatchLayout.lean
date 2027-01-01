import AFSourceExactPark
namespace P2775Temporal.AFBridge

open Scan
open AFZeroSmall (LayerUnit layerRows)
open P2775Temporal P2775Tree P2775Concrete P2775Staged

theorem call_row_shape (b:Rows.Block) (base:Bridge.Batch) (rs:List Rows.Row)
    (rp:0<b.R) (rm:rs∈Rows.calls b base) (r:Rows.Row) (m:r∈rs) :
    0<r.i ∧ r.i≤b.R ∧ r=Rows.row b r.i r.u r.virt := by
  change rs∈Rows.batches b (base.f 0).b (base.f (base.m-1)).b at rm
  simp only [Rows.batches,List.mem_append,List.mem_singleton,List.mem_map] at rm
  rcases rm with (rfl|⟨u,um,rfl⟩)|⟨c,cm,rfl⟩
  · unfold Rows.terminal at m
    obtain ⟨u,um,rfl⟩:=List.mem_map.mp m
    change 0<b.R ∧ b.R≤b.R ∧ _
    exact ⟨rp,by omega,rfl⟩
  · unfold Rows.low at m
    obtain ⟨i,im,rfl⟩:=List.mem_map.mp m
    obtain ⟨j,jm,eq⟩:=List.mem_range'.mp (List.mem_filter.mp im).1
    change 0<i ∧ i≤b.R ∧ _
    exact ⟨by omega,by omega,rfl⟩
  · unfold Rows.colour at m
    obtain ⟨i,im,m⟩:=List.mem_flatMap.mp m
    obtain ⟨j,jm,eq⟩:=List.mem_range'.mp im
    obtain ⟨k,km,kc,rfl⟩:=(Rows.chunk_mem (b:=b)).mp m
    obtain ⟨z,zm,ce⟩:=List.mem_range'.mp cm
    change 0<i ∧ i≤b.R ∧ _
    exact ⟨by omega,by omega,rfl⟩

theorem layout_call_row_shape {T:RootedTree} (L:AFSourceLayout.Layout) (t:Ticket)
    (non:t.2.2.1+1<t.2.2.2)
    (base:Bridge.Batch) (rs:List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make (layoutSlice L t)) base) (r:Rows.Row) (m:r∈rs) :
    0<r.i ∧ r.i≤t.2.2.2-t.2.2.1 ∧ r=Rows.row (Rows.make (layoutSlice L t)) r.i r.u r.virt :=
  call_row_shape _ base rs (by change 0<t.2.2.2-t.2.2.1;omega) rm r m

theorem layout_call_good {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (base:Bridge.Batch) (rs:List Rows.Row) (rm:rs∈Rows.calls (Rows.make (layoutSlice L t)) base)
    (r:Rows.Row) (m:r∈rs) : Rows.Good r :=
  ((Rows.families (Rows.local_of_slice (layout_slice_geom vs va nmax L eq t tm).1)
       (base.f 0).b (base.f (base.m-1)).b).2 rs rm).good r m

theorem layout_call_row_match {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2) (base:Bridge.Batch) (rs:List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make (layoutSlice L t)) base) (r:Rows.Row) (m:r∈rs) :
    AFHighActual.RowMatch (Rows.req r) (rowPrefix (L.units.drop t.2.2.1) r.i)
      (rowWindowPrices (L.units.drop t.2.2.1) (t.2.2.2-t.2.2.1) r.i) := by
  have q:=layout_call_row_shape (T:=T) L t non base rs rm r m
  have b:=ticket_first_bound T.vertices.length (layoutSchedule T.vertices.length L) t tm
  rw [layout_schedule_length] at b
  have hi:r.i≤(L.units.drop t.2.2.1).length:=by simp;omega
  have hg:=layout_call_good vs va nmax L eq t tm base rs rm r m
  have hh:Rows.Good (Rows.row (Rows.make (layoutSlice L t)) r.i r.u r.virt):=q.2.2 ▸ hg
  exact (q.2.2.symm ▸ layout_row_match vs va L eq t r.i r.u r.virt hi hh)

noncomputable def layout_call_park {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2) (base:Bridge.Batch) (rs:List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make (layoutSlice L t)) base) (r:Rows.Row) (m:r∈rs) :
    AFParkingCover.ExactParkSource (rowPrefix (L.units.drop t.2.2.1) r.i)
      (geometryFromSlice t (layoutSlice L t)).template.park (Rows.req r) := by
  have q:=layout_call_row_shape (T:=T) L t non base rs rm r m
  exact q.2.2.symm ▸ layout_exact_park vs va nmax L eq t tm non r.i q.1 q.2.1 r.u r.virt

#print axioms call_row_shape
#print axioms layout_call_row_shape
#print axioms layout_call_good
#print axioms layout_call_row_match
#print axioms layout_call_park


theorem relative_prices_range (xs:List Int) (o:Int) (h:Rows.Source xs o) :
    ∀ v∈relativePrices xs o,-Bridge.slope≤v ∧ v≤Bridge.slope := by
  intro v vm
  obtain ⟨x,xm,rfl⟩:=List.mem_map.mp vm
  obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp xm
  have e:=h.range i hi
  simp [Rows.item,List.getElem?_eq_getElem hi,eq] at e
  unfold Bridge.slope
  omega

theorem layout_prefix_sorted {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (l i:Nat) :
    ∀ r∈rowPrefix (L.units.drop l) i,r.side.Pairwise (·≤·) := by
  apply AFHighDispatch.source_sorted_rows vs va
  intro r rm
  have e:layerRows ((L.units.drop l).take i)++layerRows ((L.units.drop l).drop i)
      =layerRows (L.units.drop l):=by rw [←layer_rows_append,List.take_append_drop]
  have m:r∈layerRows (L.units.drop l):=by rw [←e];exact List.mem_append_left _ rm
  have sub:=source_remaining_sublist L l 0
  unfold sourceRemaining at sub
  have rmem:r∈L.rows:=sub.subset (by simpa [m] using (List.mem_append_left [L.terminal] m : r∈layerRows (L.units.drop l)++[L.terminal]))
  rw [←eq]
  exact rmem

theorem layout_call_prices {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2) (base:Bridge.Batch) (rs:List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make (layoutSlice L t)) base) (r:Rows.Row) (m:r∈rs) :
    let G:=AFPrice.priceList 0 (rowPrefix (L.units.drop t.2.2.1) r.i)
    let W:=rowWindowPrices (L.units.drop t.2.2.1) (t.2.2.2-t.2.2.1) r.i
    G.Pairwise (·≤·) ∧ W.Pairwise (·≤·) ∧
      (∀ z∈G,-Bridge.slope≤z ∧ z≤Bridge.slope) ∧
      (∀ z∈W,-Bridge.slope≤z ∧ z≤Bridge.slope) := by
  let us:=L.units.drop t.2.2.1
  let R:=t.2.2.2-t.2.2.1
  let b:=Rows.make (layoutSlice L t)
  have q:=layout_call_row_shape (T:=T) L t non base rs rm r m
  have c:=ticket_first_bound T.vertices.length (layoutSchedule T.vertices.length L) t tm
  rw [layout_schedule_length] at c
  have hi:r.i≤us.length:=by unfold us;simp;omega
  have hg:=layout_call_good vs va nmax L eq t tm base rs rm r m
  have sorted:=layout_prefix_sorted vs va L eq t.2.2.1 r.i
  have real:∀ x∈us,x.real:=fun x xm=>L.unitsReal x (List.mem_of_mem_drop xm)
  have o:Rows.origin b=0:=source_slice_origin us L.terminal R
  have go:r.origin=0:=by rw [q.2.2];exact o
  have Ga:relativePrices r.past r.origin=AFPrice.priceList 0 (rowPrefix us r.i) := by
    rw [go]
    have pe:r.past=Rows.past (Rows.stations (sourceSlice us L.terminal R)) r.i:=by rw [q.2.2];rfl
    rw [pe]
    have sa:Rows.Sorted (Rows.past (Rows.stations (sourceSlice us L.terminal R)) r.i):=pe ▸ hg.old.sorted
    simpa [relativePrices] using source_prefix_side_equal us L.terminal R r.i hi real sorted sa
  have Wa:relativePrices r.next r.origin=rowWindowPrices us R r.i := by
    rw [go]
    have ne:r.next=Rows.win (Rows.make (sourceSlice us L.terminal R)) r.i:=by rw [q.2.2];rfl
    rw [ne]
    have sa:Rows.Sorted (Rows.win (Rows.make (sourceSlice us L.terminal R)) r.i):=ne ▸ hg.new.sorted
    simpa [relativePrices] using source_window_equal us L.terminal R r.i hi real sa
  change (AFPrice.priceList 0 (rowPrefix us r.i)).Pairwise (·≤·) ∧
    (rowWindowPrices us R r.i).Pairwise (·≤·) ∧ _ ∧ _
  rw [←Ga,←Wa]
  exact ⟨relative_order _ _ hg.old.sorted,relative_order _ _ hg.new.sorted,
    relative_prices_range _ _ hg.old,relative_prices_range _ _ hg.new⟩

#print axioms relative_prices_range
#print axioms layout_prefix_sorted
#print axioms layout_call_prices


noncomputable def extend_exact_park {front:List Layer} {p:Bridge.Parking} {r:Bridge.Req}
    (h:AFParkingCover.ExactParkSource front p r) (d:r.d=front.length) (tail:List Layer) :
    AFParkingCover.ExactParkSource (front++tail) p r := by
  have dp:r.d.toNat=front.length:=by omega
  have eq:(front++tail).take r.d.toNat=front:=by rw [dp,List.take_left]
  have ef:front.take r.d.toNat=front:=by rw [dp,List.take_length]
  refine ⟨⟨h.localS,h.globalS,h.prefixOf,h.kmin,h.localGap,?_,h.lastMatch,h.sequence,?_,?_⟩,
    h.seqLen,h.needReach,h.needMin⟩
  · rw [eq]
    exact h.stationMatch.trans (congrArg (AFHighDispatch.layerCoords 0) ef)
  · rw [dp,List.length_append]
    omega
  · rw [eq,←ef]
    exact h.nonterminal

theorem source_req_of_prefix {front tail:List Layer} {p:Bridge.Parking} {r:Bridge.Req} {W:List Int}
    (row:AFHighActual.RowMatch r front W) (park:AFParkingCover.ExactParkSource front p r)
    (sorted:∀ w∈front,w.side.Pairwise (·≤·)) :
    AFPhysicalBatch.SourceReq (front++tail) p r := by
  have dp:r.d.toNat=front.length:=by have:=row.d;omega
  have eq:(front++tail).take r.d.toNat=front:=by rw [dp,List.take_left]
  let ep:=extend_exact_park park row.d tail
  refine ⟨ep.len,?_,?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact row.gl
  · rw [eq]
    exact row.H
  · rw [eq]
    exact row.F
  · rw [eq]
    exact row.gp
  · rw [eq]
    exact sorted
  · intro a ha t ht xs he
    exact AFPhysicalBatch.parking_permitted ep.toParkSource a ha t ht he

theorem row_prefix_append (us:List LayerUnit) (i:Nat) :
    rowPrefix us i++layerRows (us.drop i)=layerRows us := by
  unfold rowPrefix
  rw [←layer_rows_append,List.take_append_drop]

theorem layout_call_source_req {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2) (base:Bridge.Batch) (rs:List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make (layoutSlice L t)) base) (r:Rows.Row) (m:r∈rs)
    (tail:List Layer) :
    AFPhysicalBatch.SourceReq (layerRows (L.units.drop t.2.2.1)++tail)
      (geometryFromSlice t (layoutSlice L t)).template.park (Rows.req r) := by
  let us:=L.units.drop t.2.2.1
  have row:=layout_call_row_match vs va nmax L eq t tm non base rs rm r m
  have park:=layout_call_park vs va nmax L eq t tm non base rs rm r m
  have sorted:=layout_prefix_sorted vs va L eq t.2.2.1 r.i
  have src:=source_req_of_prefix (tail:=layerRows (us.drop r.i)++tail) row park sorted
  have e:=row_prefix_append us r.i
  rw [←List.append_assoc,e] at src
  exact src

theorem layout_batch_physical {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2) (base:Bridge.Batch) (rs:List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make (layoutSlice L t)) base)
    (park:base.park=(geometryFromSlice t (layoutSlice L t)).template.park)
    (cols:∀ j,j<base.m→2≤(base.f j).a)
    (tail:List Layer) :
    Bridge.Layout (Rows.assemble base rs) (AFPhysicalBatch.site (layerRows (L.units.drop t.2.2.1)++tail)) := by
  apply AFPhysicalBatch.layout_from_source
  · intro i hi
    change i<rs.length at hi
    rw [Rows.ask_eq base hi]
    change AFPhysicalBatch.SourceReq _ base.park _
    rw [park]
    exact layout_call_source_req vs va nmax L eq t tm non base rs rm rs[i] (List.getElem_mem hi) tail
  · exact cols

#print axioms extend_exact_park
#print axioms source_req_of_prefix
#print axioms layout_call_source_req
#print axioms layout_batch_physical


theorem ticket_input_high (n:Nat) (xs:List SchedUnit) (es:List StageEvent) (t:Ticket)
    (v:Label) (vm:v∈ticketInput n xs es t) :
    2≤v.v.a ∧ 0<v.v.l ∧ 32<v.v.b ∧ key v.v=(t.2.1:Int) := by
  obtain ⟨e,em,ix,m,h⟩:=(ticket_input_member n xs es t v).mp vm
  unfold ticketFilter at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hh:=h.2
  unfold segmentEligible at hh
  simp only [decide_eq_true_eq] at hh
  exact ⟨hh.2.2.1,hh.2.2.2,hh.2.1,h.1.1⟩

theorem ticket_base_high (n:Nat) (xs:List SchedUnit) (es:List StageEvent) (t:Ticket) (template:Bridge.Batch) :
    ∀ j,j<(ticketBase template (ticketInput n xs es t)).m→
      2≤((ticketBase template (ticketInput n xs es t)).f j).a := by
  intro j hj
  let input:=ticketInput n xs es t
  have m:j<(segmentColumns input).length:=hj
  have q:=ticket_input_high n xs es t (segmentColumns input)[j] ((segment_columns_mem input _).mp (List.getElem_mem m))
  change 2≤((ticketBase template input).f j).a
  simp [ticketBase,List.getElem?_eq_getElem m,bridgeOfLabel,q.1]

theorem exact_ticket_batch_layout {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2) (es:List StageEvent) (rs:List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make (layoutSlice L t))
      (ticketBase (geometryFromSlice t (layoutSlice L t)).template (ticketInput T.vertices.length (layoutSchedule T.vertices.length L) es t)))
    (tail:List Layer) :
    Bridge.Layout (Rows.assemble
      (ticketBase (geometryFromSlice t (layoutSlice L t)).template (ticketInput T.vertices.length (layoutSchedule T.vertices.length L) es t)) rs)
      (AFPhysicalBatch.site (layerRows (L.units.drop t.2.2.1)++tail)) :=
  layout_batch_physical vs va nmax L eq t tm non _ rs rm rfl
    (ticket_base_high T.vertices.length (layoutSchedule T.vertices.length L) es t _) tail

theorem exact_source_ticket_batch_contract {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A)
    (ha:A s=true) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2) (rs:List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make (layoutSlice L t))
      (ticketBase (geometryFromSlice t (layoutSlice L t)).template (ticketInput T.vertices.length (layoutSchedule T.vertices.length L) (exactSourceEvents G s A L) t)))
    (tail:List Layer) :
    let base:=ticketBase (geometryFromSlice t (layoutSlice L t)).template (ticketInput T.vertices.length (layoutSchedule T.vertices.length L) (exactSourceEvents G s A L) t)
    Bridge.Arrays (Rows.assemble base rs) ∧ Bridge.Chain (Rows.assemble base rs) ∧
      Bridge.Layout (Rows.assemble base rs) (AFPhysicalBatch.site (layerRows (L.units.drop t.2.2.1)++tail)) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let es:=exactSourceEvents G s A L
  let template:=(geometryFromSlice t (layoutSlice L t)).template
  let input:=ticketInput n xs es t
  let base:=ticketBase template input
  have v:=exact_source_valid G vs ns va ha nmax L eq
  have good:∀ v∈input,key v.v=(t.2.1:Int) ∧ Bridge.Word v.c := by
    intro u um
    have k:=(ticket_input_high n xs es t u um).2.2.2
    obtain ⟨e,em,_,m,_⟩:=(ticket_input_member n xs es t u).mp um
    exact ⟨k,(v.2.2 e em).2.2.2.1 u m⟩
  have cols:Rows.Columns base:=base_columns template input t.2.1 rfl good
  have h:=Rows.slice_arrays (layout_slice_geom vs va nmax L eq t tm).1 cols rm
  exact ⟨h.1,h.2,exact_ticket_batch_layout vs va nmax L eq t tm non es rs rm tail⟩

#print axioms ticket_input_high
#print axioms ticket_base_high
#print axioms exact_ticket_batch_layout
#print axioms exact_source_ticket_batch_contract

end P2775Temporal.AFBridge