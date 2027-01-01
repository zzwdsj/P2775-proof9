import AFSourceHigh
import AFSourceBatchLayout
namespace AFSourceDispatch
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows)
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy AFHighActual AFParkingCover AFSourceHigh AFSourcePriceCover
open AFSourceRequestCover

theorem actual_exact_segment {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ticket:P2775Temporal.AFBridge.Ticket)
    (tm:ticket∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:ticket.2.2.1+1<ticket.2.2.2)
    (ok:Rows.SliceOK (layoutSlice L ticket))
    (base:Bridge.Batch) (cols:Rows.Columns base)
    (parkEq:base.park=(geometryFromSlice ticket (layoutSlice L ticket)).template.park)
    (init:∀ j,j<base.m→RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units ticket.2.2.1) (entry (base.f j)))
    (hE:∀ e∈entries base,InputOK base.park.k e)
    (j i:Nat) (jcap:j<base.m)
    (ip:0<i) (hi:i≤ticket.2.2.2-ticket.2.2.1)
    {w:State} {xs:List (Layer×Pick)} {c n:Int}
    (tr:AFFixed.SatRun (entry (base.f j)).state xs w c)
    (rowsEq:xs.map Prod.fst=rowPrefix (L.units.drop ticket.2.2.1) i)
    (post:Run w (sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i) n)
    (boundary:i=ticket.2.2.2-ticket.2.2.1∨w.b≤32)
    (hne:xs≠[]) :
    ∃ qs∈Rows.calls (Rows.make (layoutSlice L ticket)) base,
      ∃ z∈Bridge.writes (Rows.assemble base qs),
        z.dst=base.l+i∧RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units ticket.2.2.1++xs.map Prod.fst) (entry z.state)∧
        (entry z.state).state.b=w.b∧AFPrice.stock (entry z.state).state=AFPrice.stock w∧
        ∃ a,Run (entry z.state).state (sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i) a∧
          (entry z.state).cost+a≤(base.f j).c+c+n:=by
  have lay:∀ qs∈Rows.calls (Rows.make (layoutSlice L ticket)) base,
      Bridge.Layout (Rows.assemble base qs) (site (layerRows (L.units.drop ticket.2.2.1))):=by
    intro qs qm
    have ha:∀ j,j<base.m→2≤(base.f j).a:=by
      intro j hj
      exact (hE _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)).2.2.1
    simpa using layout_batch_physical vs va nmax L eq ticket tm non base qs qm parkEq ha []
  let sl:=layoutSlice L ticket
  let block:=Rows.make sl
  let us:=L.units.drop ticket.2.2.1
  let K:=ticket.2.2.2-ticket.2.2.1
  let t:State:=(entry (base.f j)).state
  let cost:Int:=(base.f j).c
  have hpos:0<w.b:=AFHighDispatch.saturated_nonempty_positive tr hne
  have cap:i≤us.length:=by
    have ht:=ok.finish
    change K≤us.length at ht
    omega
  have cv:i<sl.R→32<w.b→w.b-32≤(rowWindowPrices us K i).length:=by
    intro hh hlow
    rcases boundary with h|h
    · change i<K at hh;omega
    · omega
  obtain ⟨qs,qm,k,hk,ki,ku,kv,req⟩:=actual_source_request vs va L eq ticket ok base cols j i jcap ip hi tr rowsEq post cv
  let b:=Rows.assemble base qs
  have vf:decide (i<sl.R ∧32<w.b)=false:=by
    apply decide_eq_false
    intro ⟨hh,hlo⟩
    rcases boundary with h|h
    · change i<K at hh;omega
    · omega
  rw [vf] at req kv
  have good:Rows.Good (Rows.row block i w.b false):=Rows.row_ok (Rows.local_of_slice ok) hi hpos (by simp)
  have hm0:=layout_row_match vs va L eq ticket i w.b false cap good
  have hm:RowMatch (b.ask k) (xs.map Prod.fst) (rowWindowPrices us K i):=by
    change RowMatch ((Rows.assemble base qs).ask k) _ _
    rw [req,rowsEq]
    exact hm0
  obtain ⟨hp0,_⟩:=source_row_park vs va nmax L eq ticket tm non i ip hi w.b false ok good
  have hp:ExactParkSource (layerRows us) b.park (b.ask k):=by
    change ExactParkSource (layerRows us) base.park ((Rows.assemble base qs).ask k)
    rw [parkEq,req]
    exact hp0
  have take:xs.map Prod.fst=(layerRows us).take (b.ask k).d.toNat:=by
    rw [hm.d,rowsEq]
    simpa using prefix_is_take us i
  have sort:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·):=by
    apply AFHighDispatch.source_sorted_rows vs va
    intro r hr
    rw [←eq,AFSourceLayout.rows_eq]
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    rw [rowsEq] at hr
    unfold rowPrefix layerRows at hr
    unfold layerRows
    obtain ⟨l,hl,hr⟩:=List.mem_flatten.mp hr
    obtain ⟨u,hu,he⟩:=List.mem_map.mp hl
    exact List.mem_flatten.mpr ⟨l,List.mem_map.mpr ⟨u,List.mem_of_mem_drop (List.mem_of_mem_take hu),he⟩,hr⟩
  have price:=source_price_bounds vs va L eq ticket ok i hi
  have hG:∀ z∈priceList 0 (xs.map Prod.fst),0≤z∧z≤2000:=by rw [rowsEq];exact price.1
  have gcap:(priceList 0 (xs.map Prod.fst)).length≤1000:=by rw [rowsEq];exact price.2.2.1
  have wc:Bridge.Word cost:=cols.costs j jcap
  have pen:rowBase ⟨t,cost⟩ (xs.map Prod.fst) w.b<R:=
    (safe_penalty (e:=⟨t,cost⟩) wc hG gcap (W:=[]) (v:=0) (by simp) (by simp)).1
  have old:⟨t,cost⟩∈entries b:=List.mem_map.mpr ⟨j,List.mem_range.mpr jcap,rfl⟩
  have eok:=hE ⟨t,cost⟩ old
  have hv:Valid t:=eok.1
  have ava:2≤t.a:=eok.2.2.1
  have hl:1≤t.l:=by
    have hstock:t.a+t.l=base.park.k:=eok.2.1
    have hab:t.a≤base.park.k-1:=eok.2.2.2.1
    omega
  have hstock:4≤AFFixed.stock t:=by
    have hs:AFFixed.stock t=base.park.k:=eok.2.1
    have hk:=hp.kmin
    change 4≤base.park.k at hk
    omega
  have bh:(b.ask k).holes=((sourceRemaining us L.terminal i).map holes).sum:=by rw [req];rfl
  have bt:(b.ask k).tasks=((sourceRemaining us L.terminal i).map targets).sum:=by rw [req];rfl
  obtain ⟨z,zm,dest,real,zb,zk,za,a,run,fee⟩:=AFHighExact.exact_callback_cover
    (Rows.slice_arrays ok cols qm).1 (lay qs qm) hk (show 0<b.m by change 0<base.m;omega)
    init hE old tr hv ava hl hstock hpos sort hm hp take kv ku bh bt (fun z hz=>(hG z hz).1) pen post
  refine ⟨qs,qm,z,zm,?_,real,zb,zk,a,run,fee⟩
  rw [dest,ki]
  rfl
#print axioms actual_exact_segment
end AFSourceDispatch
