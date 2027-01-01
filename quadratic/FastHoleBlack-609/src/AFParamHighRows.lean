import AFParamTicket
namespace AFParamHighRows
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows)
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy AFHighActual AFParkingCover AFSourceHigh AFSourcePriceCover
open AFSourceRequestCover
abbrev Ticket:=AFBridge.Ticket

def sl (C:Nat) (L:AFSourceLayout.Layout) (t:Ticket):Rows.Slice:=AFParameterGeometry.clipSlice C (layoutSlice L t)

theorem unclip_ok {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (t:Ticket)
    (tm:t∈allTickets C (layoutSchedule T.vertices.length L)):
    Rows.SliceOK (layoutSlice L t):=by
  have q:=ticket_first_bound C (layoutSchedule T.vertices.length L) t tm
  rw [layout_schedule_length] at q
  exact source_slice_on_tree vs va nmax L eq t.2.2.1 t.2.2.2 (by omega) q.2

theorem ok {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (t:Ticket)
    (tm:t∈allTickets C (layoutSchedule T.vertices.length L)):
    Rows.SliceOK (sl C L t):=AFParameterGeometry.clip_slice_ok _ _ (unclip_ok vs va nmax L eq C t tm)

theorem row_match {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (t:Ticket) (i:Nat) (u:Int) (virt:Bool)
    (hi:i≤(L.units.drop t.2.2.1).length)
    (h:Rows.Good (Rows.row (Rows.make (sl C L t)) i u virt)):
    RowMatch (Rows.req (Rows.row (Rows.make (sl C L t)) i u virt))
      (rowPrefix (L.units.drop t.2.2.1) i)
      (rowWindowPrices (L.units.drop t.2.2.1) (t.2.2.2-t.2.2.1) i):=by
  have good:Rows.Good (Rows.row (Rows.make (layoutSlice L t)) i u virt):=
    ⟨h.old,h.new,h.pos,h.window⟩
  have z:=layout_row_match vs va L eq t i u virt hi good
  exact ⟨z.d,z.H,z.F,z.gl,z.gp,z.wl,z.wp,z.rank⟩

noncomputable def exact_park {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (hc:C≤T.vertices.length)
    (t:Ticket) (tm:t∈allTickets C (layoutSchedule T.vertices.length L)) (non:t.2.2.1+1<t.2.2.2)
    (i:Nat) (ip:0<i) (hi:i≤t.2.2.2-t.2.2.1) (u:Int) (virt:Bool):
    ExactParkSource (rowPrefix (L.units.drop t.2.2.1) i)
      (AFParameterGeometry.geometry C L t).template.park
      (Rows.req (Rows.row (Rows.make (sl C L t)) i u virt)):=by
  let p:=source_exact_park (L.units.drop t.2.2.1) L.terminal (t.2.2.2-t.2.2.1) i t u virt
    (unclip_ok vs va nmax L eq C t tm)
    (AFParameterGeometry.gap_bound T.vertices.length C hc L t tm non) ip hi
    (fun x m=>L.unitsReal x (List.mem_of_mem_drop m))
  exact ⟨⟨p.localS,p.globalS,p.prefixOf,p.kmin,p.localGap,p.stationMatch,p.lastMatch,p.sequence,p.len,p.nonterminal⟩,
    p.seqLen,p.needReach,p.needMin⟩

theorem batch_physical {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (hc:C≤T.vertices.length)
    (t:Ticket) (tm:t∈allTickets C (layoutSchedule T.vertices.length L)) (non:t.2.2.1+1<t.2.2.2)
    (base:Bridge.Batch) (rs:List Rows.Row) (rm:rs∈Rows.calls (Rows.make (sl C L t)) base)
    (park:base.park=(AFParameterGeometry.geometry C L t).template.park)
    (cols:∀ j,j<base.m→2≤(base.f j).a) (tail:List Layer):
    Bridge.Layout (Rows.assemble base rs) (AFPhysicalBatch.site (layerRows (L.units.drop t.2.2.1)++tail)):=by
  have ok0:=ok vs va nmax L eq C t tm
  have bd:=ticket_first_bound C (layoutSchedule T.vertices.length L) t tm
  rw [layout_schedule_length] at bd
  apply AFPhysicalBatch.layout_from_source
  · intro j hj
    change j<rs.length at hj
    rw [Rows.ask_eq base hj]
    let r:=rs[j]
    have m:r∈rs:=List.getElem_mem hj
    have row:=call_row_shape _ base rs (by change 0<t.2.2.2-t.2.2.1;omega) rm r m
    have good:Rows.Good r:=((Rows.families (Rows.local_of_slice ok0) (base.f 0).b (base.f (base.m-1)).b).2 rs rm).good r m
    have ri:r.i≤t.2.2.2-t.2.2.1:=row.2.1
    have rc:r.i≤(L.units.drop t.2.2.1).length:=by simp;omega
    have rm1:Rows.Good (Rows.row (Rows.make (sl C L t)) r.i r.u r.virt):=row.2.2 ▸ good
    have mm:RowMatch (Rows.req r) (rowPrefix (L.units.drop t.2.2.1) r.i)
      (rowWindowPrices (L.units.drop t.2.2.1) (t.2.2.2-t.2.2.1) r.i):=
      row.2.2.symm ▸ row_match vs va L eq C t r.i r.u r.virt rc rm1
    let pp:ExactParkSource (rowPrefix (L.units.drop t.2.2.1) r.i) base.park (Rows.req r):=by
      rw [park]
      exact row.2.2.symm ▸ exact_park vs va nmax L eq C hc t tm non r.i row.1 row.2.1 r.u r.virt
    have src:=source_req_of_prefix (tail:=layerRows ((L.units.drop t.2.2.1).drop r.i)++tail) mm pp (layout_prefix_sorted vs va L eq t.2.2.1 r.i)
    rw [←List.append_assoc,row_prefix_append] at src
    exact src
  · exact cols

#print axioms row_match
#print axioms exact_park
#print axioms batch_physical
end AFParamHighRows

