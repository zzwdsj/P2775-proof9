import AFSourceDispatch
namespace AFSourceVirtualDispatch
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows)
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy AFHighActual AFParkingCover AFSourceHigh AFSourcePriceCover
open AFSourceRequestCover

theorem actual_virtual_segment {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (haS:A s=true)
    (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ticket:P2775Temporal.AFBridge.Ticket)
    (tm:ticket∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:ticket.2.2.1+1<ticket.2.2.2)
    (ok:Rows.SliceOK (layoutSlice L ticket))
    (base:Bridge.Batch) (cols:Rows.Columns base)
    (parkEq:base.park=(geometryFromSlice ticket (layoutSlice L ticket)).template.park)
    (init:∀ j,j<base.m→RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units ticket.2.2.1) (entry (base.f j)))
    (hE:∀ e∈entries base,InputOK base.park.k e)
    (j i:Nat) (jcap:j<base.m)
    (ip:0<i) (hi:i<ticket.2.2.2-ticket.2.2.1)
    {w mid:State} {xs:List (Layer×Pick)} {front:List Raw} {post:List Layer}
    {c tailCost n:Int}
    (tr:AFFixed.SatRun (entry (base.f j)).state xs w c)
    (rowsEq:xs.map Prod.fst=rowPrefix (L.units.drop ticket.2.2.1) i)
    (hr:RawTrace w front mid tailCost) (hz:mid.b=0)
    (hstation:stationTotal front≤6) (hws:∀ q∈front,q.r.side.Pairwise (·≤·))
    (hwin:∃ rest,rowWindow (L.units.drop ticket.2.2.1) (ticket.2.2.2-ticket.2.2.1) i=front.map Raw.r++rest)
    (hpost:sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i=front.map Raw.r++post)
    (g:Run mid post n) (high:32<w.b) (hne:xs≠[])
    (hrows:rows T s A=(AFZeroSmall.beforeAt L.leading L.units ticket.2.2.1++xs.map Prod.fst)++front.map Raw.r++post)
    (opt:AFGlobal.PhysicalOpt T s A B) (bound:(B:Int)=(base.f j).c+c+tailCost+n+T.dep s):
    ∃ qs∈Rows.calls (Rows.make (layoutSlice L ticket)) base,
      ∃ z∈Bridge.writes (Rows.assemble base qs),
        z.dst=base.l+i∧RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units ticket.2.2.1++xs.map Prod.fst) (entry z.state)∧
        ∃ raw w' a b,raw.map Raw.r=front.map Raw.r∧RawTrace (entry z.state).state raw w' a∧w'.b=0∧
          Run w' post b∧(entry z.state).cost+a+b+T.dep s≤B:=by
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
  let window:=rowWindow us K i
  let t:State:=(entry (base.f j)).state
  let cost:Int:=(base.f j).c
  let v:Nat:=(w.b-32).toNat
  have hb:w.b=32+v:=by dsimp [v];omega
  have hpos:0<w.b:=by omega
  have cap:i≤us.length:=by
    have ht:=ok.finish
    change K≤us.length at ht
    omega
  have len:(rowPrefix us i).length=xs.length:=by
    have h:=congrArg List.length rowsEq
    simpa using h.symm
  have vcap:v≤(rowWindowPrices us K i).length:=by
    unfold rowWindowPrices
    rw [len]
    exact virtual_window_cap hr hz v hb hstation xs.length hwin
  have fullRun:=AFShort.rawTrace_append_run hr g
  rw [←hpost] at fullRun
  have cv:i<sl.R→32<w.b→w.b-32≤(rowWindowPrices us K i).length:=by intros;omega
  obtain ⟨qs,qm,k,hk,ki,ku,kv,req⟩:=actual_source_request vs va L eq ticket ok base cols j i jcap ip (by change i≤K;omega) tr rowsEq fullRun cv
  let b:=Rows.assemble base qs
  have vt:decide (i<sl.R ∧32<w.b)=true:=by
    apply decide_eq_true
    exact ⟨hi,high⟩
  rw [vt] at req kv
  have dummy:Rows.Good (Rows.row block i 1 false):=Rows.row_ok (Rows.local_of_slice ok) (by change i≤K;omega) (by omega) (by simp)
  have dummyMatch:=layout_row_match vs va L eq ticket i 1 false cap dummy
  have wnd:(Rows.win block i).length=(rowWindowPrices us K i).length:=dummyMatch.wl
  have good:Rows.Good (Rows.row block i w.b true):=Rows.row_ok (Rows.local_of_slice ok) (by change i≤K;omega) hpos (by
    intro _
    rw [wnd]
    omega)
  have hm0:=layout_row_match vs va L eq ticket i w.b true cap good
  have hm:RowMatch (b.ask k) (xs.map Prod.fst) (AFSelection.sortInt (fullPriceList xs.length window)):=by
    change RowMatch ((Rows.assemble base qs).ask k) _ _
    rw [req,rowsEq]
    change RowMatch (Rows.req (Rows.row block i w.b true)) (rowPrefix us i) (AFSelection.sortInt (fullPriceList xs.length (rowWindow us K i)))
    rw [←len]
    exact hm0
  obtain ⟨hp0,_⟩:=source_row_park vs va nmax L eq ticket tm non i ip (by omega) w.b true ok good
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
  have price:=source_price_bounds vs va L eq ticket ok i (by change i≤K;omega)
  have hG:∀ z∈priceList 0 (xs.map Prod.fst),0≤z∧z≤2000:=by rw [rowsEq];exact price.1
  have gcap:(priceList 0 (xs.map Prod.fst)).length≤1000:=by rw [rowsEq];exact price.2.2.1
  have hW:∀ z∈AFSelection.sortInt (fullPriceList xs.length window),0≤z∧z≤2000:=by
    rw [←len]
    exact price.2.1
  have wcap:(AFSelection.sortInt (fullPriceList xs.length window)).length≤1000:=by
    rw [←len]
    exact price.2.2.2
  have wc:Bridge.Word cost:=cols.costs j jcap
  have pen:rowBase ⟨t,cost⟩ (xs.map Prod.fst) w.b+AFProject.pref (AFSelection.sortInt (fullPriceList xs.length window)) v<R:=
    (safe_penalty (e:=⟨t,cost⟩) wc hG gcap hW wcap).2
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
  have bh:(b.ask k).holes=((front.map Raw.r++post).map holes).sum:=by rw [req,←hpost];rfl
  have bt:(b.ask k).tasks=((front.map Raw.r++post).map targets).sum:=by rw [req,←hpost];rfl
  have gR:∀ z∈priceList 0 (xs.map Prod.fst),0≤z∧z≤R:=by intro z hz;have :=hG z hz;change 0≤z∧z≤1099511627776;omega
  have wR:∀ z∈AFSelection.sortInt (fullPriceList xs.length window),0≤z∧z<R:=by intro z hz;have :=hW z hz;change 0≤z∧z<1099511627776;omega
  obtain ⟨z,zm,dest,real,raw,w',a,c',rrows,rtrace,rzero,run,fee⟩:=
    AFHighVirtual.virtual_callback_cover vs ns va haS (Rows.slice_arrays ok cols qm).1 (lay qs qm) hk (show 0<b.m by change 0<base.m;omega)
    init hE old tr hv ava hl hstock hne v hb sort hm hp take kv ku bh bt gR wR pen hr hz hstation hws hwin g hrows opt bound
  refine ⟨qs,qm,z,zm,?_,real,raw,w',a,c',rrows,rtrace,rzero,run,fee⟩
  rw [dest,ki]
  rfl
#print axioms actual_virtual_segment
end AFSourceVirtualDispatch
