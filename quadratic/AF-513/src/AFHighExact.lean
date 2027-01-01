import AFHighCover
namespace AFHighExact
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy AFHighActual AFParkingCover AFHighCover
theorem exact_callback_cover {T:RootedTree} {s:Nat} {A:Holes} {pre whole post:List Layer}
    {b:Bridge.Batch} {i:Nat} {W:List Int}
    (arr:Bridge.Arrays b) (lay:Bridge.Layout b (site whole)) (hi:i<b.n) (hm0:0<b.m)
    (init:∀ j,j<b.m→RealEntry T s A pre (entry (b.f j)))
    (hE:∀ e∈entries b,InputOK b.park.k e)
    {t u:State} {xs:List (Layer×Pick)} {c cost tail:Int}
    (old:⟨t,cost⟩∈entries b)
    (tr:AFFixed.SatRun t xs u c) (hv:Valid t) (ha:2≤t.a) (hl:1≤t.l)
    (hk:4≤AFFixed.stock t) (hb:0<u.b)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (hm:RowMatch (b.ask i) (xs.map Prod.fst) W)
    (hp:ExactParkSource whole b.park (b.ask i))
    (htake:xs.map Prod.fst=whole.take (b.ask i).d.toNat)
    (exact:(b.ask i).virt=false) (target:(b.ask i).u=u.b)
    (holes:(b.ask i).holes=(post.map holes).sum)
    (tasks:(b.ask i).tasks=(post.map targets).sum)
    (hG:∀ z∈priceList 0 (xs.map Prod.fst),0≤z)
    (penalty:rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b<R)
    (g:Run u post tail):
    ∃ z∈Bridge.writes b,z.dst=b.l+(b.ask i).i∧
      RealEntry T s A (pre++xs.map Prod.fst) (entry z.state)∧
      (entry z.state).state.b=u.b∧
      AFPrice.stock (entry z.state).state=AFPrice.stock u∧
      u.a≤(entry z.state).state.a∧
      ∃ n,Run (entry z.state).state post n∧(entry z.state).cost+n≤cost+c+tail:=by
  let S:=hp.localS
  have stk:AFFixed.stock t=b.park.k:=(hE _ old).2.1
  have hS:S.pos=AFParkCoords.stationCoords 0 xs:=by
    change hp.localS.pos=_
    rw [hp.stationMatch,←htake,←AFHighDispatch.coords_picks]
  have hgap:noBigGap S (AFFixed.stock t):=by rw [stk];exact hp.localGap
  have hreal:∀ e∈entries b,RealEntry T s A pre e:=by
    intro e he
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he
    exact init j (List.mem_range.mp hj)
  have hE':∀ e∈entries b,InputOK (AFFixed.stock t) e:=by rwa [stk]
  have hsel:SelectFour (entries b) (emitted b i) (exactScore R (xs.map Prod.fst) u.b):=by
    apply actual_select_four arr i hi hm0
    intro j hj
    rw [(exact_score_match hm exact (b.f j)).1,target]
  obtain ⟨e,he,heE,ys,hy,w,m,htr,hr,wb,wk,wa,park,n,htail,hcost⟩:=
    selected_exact_handoff tr hv ha hl hk hb hs S hS hgap R (by decide) hG cost
      (entries b) (emitted b i) old hE' hreal hsel penalty g
  obtain ⟨q,j,flags,hq,hmin,hqj,hj4,hct,hstop,hmode,hav⟩:=park
  have stk':AFVirtualHandoff.stock t=b.park.k:=stk
  rw [stk'] at hq hmin hct hav
  have len:(xs.map Prod.fst).length=xs.length:=by simp
  have hq':((xs.map Prod.fst).length:Int)≤reach hp.localS b.park.k (b.park.k-1) q:=by rwa [len]
  have hm':∀ j<q,¬((xs.map Prod.fst).length:Int)≤reach hp.localS b.park.k (b.park.k-1) j:=by rwa [len]
  have hh:∀ v,(i,v)∈(Bridge.selected b).calls→entry (b.f v)=e→w.b=(b.ask i).u-Bridge.back (b.ask i) (b.f v):=by
    intro v _ _
    rw [target,(exact_score_match hm exact (b.f v)).2,wb]
    simp
  have hc:stopCount (oldModes ys)=j:=by rwa [hmode]
  have hsort:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·):=hs
  have hav':w.a=reach hp.localS b.park.k e.state.a j-(xs.map Prod.fst).length:=by rwa [len]
  obtain ⟨z,hz,hd,hzstate,hprice,hrealz,hzrun⟩:=
    emit_sat_real arr lay init hm hp htake hsort holes tasks he (hE _ heE) htr hy hh hq' hm' hqj hj4 hct hc hav' htail
  refine ⟨z,hz,hd,hrealz,?_,?_,?_,n,hzrun,by omega⟩
  · rw [hzstate,wb]
  · rw [hzstate];exact wk
  · rw [hzstate];exact wa
#print axioms exact_callback_cover
end AFHighExact
