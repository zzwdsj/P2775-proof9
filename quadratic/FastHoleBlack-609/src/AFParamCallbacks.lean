import AFParamEmit
namespace AFParamCallbacks
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy AFHighActual AFParkingCover AFHighCover
theorem exact_callback_cover {T:RootedTree} {s:Nat} {A:Holes} {pre whole post:List Layer}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (haS:A s=true)
    (C B:Nat) (cc:OptimalCappedBudget.cap G ⟨s,A⟩≤C) (opt:TeachingOptFilter.Opt T ⟨s,A⟩ B)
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
    (holes:(b.ask i).holes=min (C:Int) ((post.map holes).sum))
    (tasks:(b.ask i).tasks=min (C:Int) ((post.map targets).sum))
    (hG:∀ z∈priceList 0 (xs.map Prod.fst),0≤z)
    (penalty:rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b<R)
    (g:Run u post tail) (shape:(pre++xs.map Prod.fst)++post=Scan.rows T s A) (bound:cost+c+tail+T.dep s≤(B:Int)):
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
    AFParamEmit.emit_sat_real G vs ns va haS C B cc opt shape arr lay init hm hp htake hsort holes tasks he (hE _ heE) htr hy hh hq' hm' hqj hj4 hct hc hav' htail (by omega)
  refine ⟨z,hz,hd,hrealz,?_,?_,?_,n,hzrun,by omega⟩
  · rw [hzstate,wb]
  · rw [hzstate];exact wk
  · rw [hzstate];exact wa

theorem virtual_callback_cover {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (C:Nat) (cc:OptimalCappedBudget.cap G ⟨s,A⟩≤C)
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (haS:A s=true)
    {pre whole post window:List Layer} {front:List Raw}
    {b:Bridge.Batch} {i:Nat}
    (arr:Bridge.Arrays b) (lay:Bridge.Layout b (site whole)) (hi:i<b.n) (hm0:0<b.m)
    (init:∀ j,j<b.m→RealEntry T s A pre (entry (b.f j)))
    (hE:∀ e∈entries b,InputOK b.park.k e)
    {t u mid:State} {xs:List (Layer×Pick)} {c cost tailCost tail:Int}
    (old:⟨t,cost⟩∈entries b)
    (tr:AFFixed.SatRun t xs u c) (hv:Valid t) (ha:2≤t.a) (hl:1≤t.l)
    (hk:4≤AFFixed.stock t) (hne:xs≠[]) (v:Nat) (hb:u.b=32+v)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (hm:RowMatch (b.ask i) (xs.map Prod.fst) (AFSelection.sortInt (fullPriceList xs.length window)))
    (hp:ExactParkSource whole b.park (b.ask i))
    (htake:xs.map Prod.fst=whole.take (b.ask i).d.toNat)
    (virt:(b.ask i).virt=true) (target:(b.ask i).u=u.b)
    (holes:(b.ask i).holes=min (C:Int) (((front.map Raw.r++post).map holes).sum))
    (tasks:(b.ask i).tasks=min (C:Int) (((front.map Raw.r++post).map targets).sum))
    (hG:∀ z∈priceList 0 (xs.map Prod.fst),0≤z∧z≤R)
    (hW:∀ z∈AFSelection.sortInt (fullPriceList xs.length window),0≤z∧z<R)
    (penalty:rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b+
      AFProject.pref (AFSelection.sortInt (fullPriceList xs.length window)) v<R)
    (ht:RawTrace u front mid tailCost) (hz:mid.b=0)
    (hstation:stationTotal front≤6)
    (hws:∀ q∈front,q.r.side.Pairwise (·≤·))
    (hw:∃ rest,window=front.map Raw.r++rest) (g:Run mid post tail)
    (hrows:rows T s A=(pre++xs.map Prod.fst)++front.map Raw.r++post)
    (opt:AFGlobal.PhysicalOpt T s A B) (hB:(B:Int)=cost+c+tailCost+tail+T.dep s):
    ∃ z∈Bridge.writes b,z.dst=b.l+(b.ask i).i∧
      RealEntry T s A (pre++xs.map Prod.fst) (entry z.state)∧
      ∃ qs w' a n,qs.map Raw.r=front.map Raw.r∧
        RawTrace (entry z.state).state qs w' a∧w'.b=0∧
        Run w' post n∧(entry z.state).cost+a+n+(T.dep s:Int)≤B:=by
  let S:=hp.localS
  let W:=AFSelection.sortInt (fullPriceList xs.length window)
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
  have hvNat:Bridge.v (b.ask i)=v:=by
    unfold Bridge.v
    rw [virt,if_pos rfl,target,hb]
    omega
  have gs:(priceList 0 (xs.map Prod.fst)).Pairwise (·≤·):=priceList_sorted 0 _ hs
  have ws:W.Pairwise (·≤·):=AFSelection.sortInt_sorted _
  have gb:∀ z∈priceList 0 (xs.map Prod.fst),-R≤z∧z≤R:=by
    intro z hz
    have h:=hG z hz
    have hr:0≤R:=by decide
    omega
  have wb:∀ z∈W,-R≤z∧z≤R:=by
    intro z hz
    have h:=hW z hz
    have hr:0≤R:=by decide
    omega
  have matchAll:∀ j,j<b.m→Bridge.value (b.ask i) (b.f j)=virtualBase R
      (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v (entry (b.f j))∧
      Bridge.back (b.ask i) (b.f j)=virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v (entry (b.f j)):=by
    intro j hj
    have hd:Bridge.Data (b.ask i) (b.f j):=(Bridge.from_arrays arr).cells i j hi hj
    have he:=virtual_score_match hm virt (b.f j) hd gs ws gb wb
    rwa [hvNat] at he
  have hsel:SelectFour (entries b) (emitted b i) (virtualBase R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v):=
    actual_select_four arr i hi hm0 _ (fun j hj=>(matchAll j hj).1)
  obtain ⟨e,he,heE,ys,hy,w,m,htr,hr,hrel,park,qs,w',a,n,hqs,hraw,hzero,hTail,hcost⟩:=
    AFVirtualShort.selected_virtual_short_handoff vs ns va haS tr hv ha hl hk hs S hS hgap hne v hb
      R (by decide) hG hW (entries b) (emitted b i) old hE' hreal hsel penalty ht hz hstation hws hw g hrows opt hB
  obtain ⟨q,j,hq,hmin,hqj,hj4,hct,hc,hav⟩:=park
  rw [stk] at hq hmin hct hav
  have len:(xs.map Prod.fst).length=xs.length:=by simp
  have hq':((xs.map Prod.fst).length:Int)≤reach hp.localS b.park.k (b.park.k-1) q:=by rwa [len]
  have hm':∀ j<q,¬((xs.map Prod.fst).length:Int)≤reach hp.localS b.park.k (b.park.k-1) j:=by rwa [len]
  have hh:∀ v,(i,v)∈(Bridge.selected b).calls→entry (b.f v)=e→w.b=(b.ask i).u-Bridge.back (b.ask i) (b.f v):=by
    intro v' hsel heq
    obtain ⟨_,d,_,top⟩:=(Bridge.selection (Bridge.from_arrays arr)).sound i v' hsel
    have vlt:v'<b.m:=top.1
    rw [target,(matchAll v' vlt).2,heq]
    have hd:=hrel.2.2.2.2.1
    change u.b=w.b+(virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e:Int) at hd
    omega
  have hav':w.a=reach hp.localS b.park.k e.state.a j-(xs.map Prod.fst).length:=by rwa [len]
  have fullTail:=AFShort.rawTrace_append_run hraw hTail
  rw [hqs] at fullTail
  have opt0:TeachingOptFilter.Opt T ⟨s,A⟩ B:=by
    intro j h
    exact opt j h
  have shape:(pre++xs.map Prod.fst)++(front.map Raw.r++post)=Scan.rows T s A:=by
    rw [←List.append_assoc,←hrows]
  obtain ⟨z,hz,hd,hzstate,hprice,hrealz,hzrun⟩:=
    AFParamEmit.emit_sat_real G vs ns va haS C B cc opt0 shape arr lay init hm hp htake hs holes tasks he (hE _ heE) htr hy hh hq' hm' hqj hj4 hct hc hav' fullTail (by omega)
  refine ⟨z,hz,hd,hrealz,qs,w',a,n,hqs,?_,hzero,hTail,by omega⟩
  rwa [hzstate]

#print axioms exact_callback_cover
#print axioms virtual_callback_cover
end AFParamCallbacks

