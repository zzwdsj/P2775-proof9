import AFSourcePriceCover
import AFSourceExactPark
namespace AFSourceHigh
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows)
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy AFHighActual AFParkingCover

def liftParkSource {rs whole:List Layer} {p:Bridge.Parking} {r:Bridge.Req}
    (src:ExactParkSource rs p r) (he:rs=whole.take r.d.toNat) (hd:r.d=(rs.length:Int)):
    ExactParkSource whole p r where
  localS:=src.localS
  globalS:=src.globalS
  prefixOf:=src.prefixOf
  kmin:=src.kmin
  localGap:=src.localGap
  stationMatch:=by
    have h:rs.take r.d.toNat=rs:=by rw [hd];simp
    rw [src.stationMatch,h,he]
  lastMatch:=src.lastMatch
  sequence:=src.sequence
  len:=by
    refine ⟨src.len.1,?_⟩
    have h:=congrArg List.length he
    rw [List.length_take] at h
    omega
  nonterminal:=by
    intro q hq
    apply src.nonterminal q
    have h:rs.take r.d.toNat=rs:=by rw [hd];simp
    rwa [h,he]
  seqLen:=src.seqLen
  needReach:=src.needReach
  needMin:=src.needMin

theorem prefix_is_take (us:List LayerUnit) (i:Nat):
    rowPrefix us i=(layerRows us).take (rowPrefix us i).length:=by
  have h:layerRows us=rowPrefix us i++layerRows (us.drop i):=by
    calc
      layerRows us=layerRows (us.take i++us.drop i):=congrArg layerRows (List.take_append_drop i us).symm
      _=rowPrefix us i++layerRows (us.drop i):=layer_rows_append _ _
  rw [h]
  simp

theorem source_row_park {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ticket:P2775Temporal.AFBridge.Ticket)
    (tm:ticket∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:ticket.2.2.1+1<ticket.2.2.2) (i:Nat) (ip:0<i)
    (hi:i≤ticket.2.2.2-ticket.2.2.1) (u:Int) (virt:Bool)
    (ok:Rows.SliceOK (layoutSlice L ticket))
    (good:Rows.Good (Rows.row (Rows.make (layoutSlice L ticket)) i u virt)):
    ∃ src:ExactParkSource (layerRows (L.units.drop ticket.2.2.1))
      (geometryFromSlice ticket (layoutSlice L ticket)).template.park
      (Rows.req (Rows.row (Rows.make (layoutSlice L ticket)) i u virt)), True:=by
  let sl:=layoutSlice L ticket
  let us:=L.units.drop ticket.2.2.1
  let r:=Rows.req (Rows.row (Rows.make sl) i u virt)
  have hcap:i≤us.length:=by
    have ht:=ok.finish
    change sl.R≤sl.N at ht
    change i≤sl.N
    change i≤sl.R at hi
    omega
  have hm:=layout_row_match vs va L eq ticket i u virt hcap good
  let p:ExactParkSource (rowPrefix us i) (geometryFromSlice ticket sl).template.park r:=
    layout_exact_park vs va nmax L eq ticket tm non i ip hi u virt
  have hd:r.d=(rowPrefix us i).length:=hm.d
  have he:rowPrefix us i=(layerRows us).take r.d.toNat:=by rw [hd];simpa using prefix_is_take us i
  exact ⟨liftParkSource p he hd,True.intro⟩
#print axioms liftParkSource
#print axioms prefix_is_take
#print axioms source_row_park
end AFSourceHigh
