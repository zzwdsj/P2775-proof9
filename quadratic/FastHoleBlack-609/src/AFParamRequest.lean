import AFParamHighRows
namespace AFParamRequest
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows)
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy AFHighActual AFParamHighRows
theorem actual_source_request {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (C:Nat) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ticket:P2775Temporal.AFBridge.Ticket)
    (ok:Rows.SliceOK (sl C L ticket))
    (base:Bridge.Batch) (cols:Rows.Columns base)
    (j i:Nat) (jcap:j<base.m)
    (hip:0<i) (hie:i≤(sl C L ticket).R)
    {w:State} {xs:List (Layer×Pick)} {c n:Int}
    (tr:AFFixed.SatRun (entry (base.f j)).state xs w c)
    (rowsEq:xs.map Prod.fst=rowPrefix (L.units.drop ticket.2.2.1) i)
    (post:Run w (sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i) n) (bc:w.b≤(C:Int))
    (winCap:i<(sl C L ticket).R→32<w.b→
      w.b-32≤(rowWindowPrices (L.units.drop ticket.2.2.1) (ticket.2.2.2-ticket.2.2.1) i).length):
    ∃ qs∈Rows.calls (Rows.make (sl C L ticket)) base,∃ k:Nat,k<qs.length∧
      ((Rows.assemble base qs).ask k).i=i∧((Rows.assemble base qs).ask k).u=w.b∧
      ((Rows.assemble base qs).ask k).virt=(decide (i<(sl C L ticket).R∧32<w.b))∧
      (Rows.assemble base qs).ask k=Rows.req (Rows.row (Rows.make (sl C L ticket)) i w.b (decide (i<(sl C L ticket).R∧32<w.b))):=by
  let ss:=sl C L ticket
  let block:=Rows.make ss
  have hcap:i≤(L.units.drop ticket.2.2.1).length:=by
    have ht:=ok.finish
    change ss.R≤ss.N at ht
    change i≤ss.N
    change i≤ss.R at hie
    omega
  have good:Rows.Good (Rows.row block i 1 false):=Rows.row_ok (Rows.local_of_slice ok) hie (by omega) (by simp)
  have hm:=row_match vs va L eq C ticket i 1 false hcap good
  have hc:(Rows.H block.f i:Int)=centerCount (xs.map Prod.fst):=by rw [rowsEq];exact hm.H
  have hg:(Rows.past block.f i).length=(priceList 0 (xs.map Prod.fst)).length:=by rw [rowsEq];exact hm.gl
  have hw:(Rows.win block i).length=(rowWindowPrices (L.units.drop ticket.2.2.1) (ticket.2.2.2-ticket.2.2.1) i).length:=hm.wl
  have massEq:=old_mass_eq tr (base.f j).c
  have cap:=quota_count_cap 0 xs (sat_quota tr)
  have amount:0≤(base.f j).b-(Rows.H block.f i:Int)-w.b∧
      (base.f j).b-(Rows.H block.f i:Int)-w.b≤(Rows.past block.f i).length:=by
    rw [hc,hg]
    change (base.f j).b-centerCount (xs.map Prod.fst)-w.b=sideCount xs at massEq
    omega
  have hholes:w.b≤block.holes i:=by
    have h:=AFSparseCorridor.run_debt_capacity post
    change w.b≤min (C:Int) (((sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i).map holes).sum : Int)
    simp only [Int.le_min]
    exact ⟨bc,h⟩
  have hne:xs≠[]:=by
    intro h
    rw [h] at rowsEq
    have hx:0<(L.units.drop ticket.2.2.1).length:=by omega
    have hu:(L.units.drop ticket.2.2.1)[0]?.isSome=true:=by simp [List.getElem?_eq_getElem hx]
    have hpos:0<(rowPrefix (L.units.drop ticket.2.2.1) i).length:=by
      unfold rowPrefix
      cases e:L.units.drop ticket.2.2.1 with
      | nil=>simp [e] at hx
      | cons u us=>
        cases i with
        | zero=>omega
        | succ i=>simp [layerRows,LayerUnit.rows]
    simp at rowsEq
    rw [rowsEq] at hpos
    simp at hpos
  have positive:=AFHighDispatch.saturated_nonempty_positive tr hne
  apply AFRequestCover.request_covered block base cols j i jcap hip hie w.b positive amount hholes
  intro hi hb
  rw [hw]
  exact winCap hi hb

#print axioms actual_source_request
end AFParamRequest

