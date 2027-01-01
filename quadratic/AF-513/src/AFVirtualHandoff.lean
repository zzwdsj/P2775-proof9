import AFVirtualPhysical
namespace AFVirtualHandoff
open AFVirtualPhysical
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace toRaw editedLayers)
open AFBoard
open AFVirtual (Edit)
open AFPrice AFPricePhysical

open AFParking AFParkGreedy AFParkCoords AFSourceParking
-- Closed globally optimal virtual handoff. The inbox state is a REAL
-- reached label, and the reconstructed continuation uses unmodified
-- original rows. The algorithm does not store or execute any deletion.
theorem selected_virtual_handoff {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre post window:List Layer} {front:List Raw} {t u mid:State}
    {xs:List (Layer×Pick)} {c cost tailCost tail:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t) (hA:2≤t.a) (hl:1≤t.l) (hk:4≤AFFixed.stock t)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (AFFixed.stock t))
    (hne:xs≠[]) (v:Nat) (hb:u.b=32+v) (R:Int)
    (hR:0≤R) (hG:∀ z∈priceList 0 (xs.map Prod.fst),0≤z∧z≤R)
    (hW:∀ z∈AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window),0≤z∧z<R)
    (E emitted:List Entry) (hold:⟨t,cost⟩∈E)
    (hE:∀ e∈E,InputOK (AFFixed.stock t) e)
    (hReal:∀ e∈E,RealEntry T s A pre e)
    (hsel:SelectFour E emitted (virtualBase R (priceList 0 (xs.map Prod.fst))
        (AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window)) (centerCount (xs.map Prod.fst)) v))
    (penalty:rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b+
      AFProject.pref (AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window)) v<R)
    (tr:RawTrace u front mid tailCost) (hz:mid.b=0)
    (hstation:AFSelection.Actual.stationTotal front≤6)
    (hws:∀ q∈front,q.r.side.Pairwise (·≤·))
    (hw:∃ rest,window=front.map Raw.r++rest) (g:Run mid post tail)
    (hrows:rows T s A=(pre++xs.map Prod.fst)++front.map Raw.r++post)
    (opt:AFGlobal.PhysicalOpt T s A B) (hB:(B:Int)=cost+c+tailCost+tail+T.dep s):
    ∃ e∈emitted,e∈E∧
      ∃ ys:List (Layer×Pick),ys.map Prod.fst=xs.map Prod.fst∧
      ∃ w m,AFFixed.SatRun e.state ys w m∧
        RealEntry T s A (pre++xs.map Prod.fst) ⟨w,e.cost+m⟩∧
        AFVirtual.Rel u w (virtualBack R (priceList 0 (xs.map Prod.fst))
          (AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window)) (centerCount (xs.map Prod.fst)) v e)∧
        (∃ q j, (xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) q∧
          (∀ i<q,¬(xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) i)∧
          q≤j∧j≤q+3∧realCount S (AFFixed.stock t) e.state.a j∧
          stopCount (oldModes ys)=j∧w.a=reach S (AFFixed.stock t) e.state.a j-xs.length)∧
        ∃ n,Run w (front.map Raw.r++post) n∧(e.cost+m+n+(T.dep s:Int))≤B := by
  let W:=AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window)
  have hvW:v≤W.length:=virtual_window_cap tr hz v hb hstation xs.length hw
  have hsW:W.Pairwise (·≤·):=AFSelection.sortInt_sorted _
  obtain ⟨e,he,heE,ys,hy,w,m,hr,hrel,hpark,hcost⟩:=selected_virtual_column h hv hA hl hk hs S hS hgap
    v hb R W hR hG hW hsW hvW cost E emitted hold hE hsel penalty
  have hreal:=real_entry_append_sat (hReal e heE) hr
  rw [hy] at hreal
  let old:Entry:=⟨u,cost+c⟩
  let new:Entry:=⟨w,e.cost+m⟩
  let j:=virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e
  have hG':∀ z∈priceList 0 (xs.map Prod.fst),-R≤z∧z≤R:=fun z hz=>let h:=hG z hz;⟨by omega,by omega⟩
  have hW':∀ z∈W,-R≤z∧z≤R:=fun z hz=>let h:=hW z hz;⟨by omega,by omega⟩
  have hj:j≤v:=virtual_back_valid R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e hR hG' hW' (priceList_sorted 0 _ hs) hsW hvW
  have hpre:pre++xs.map Prod.fst≠[]:=by
    intro h
    have hl:=congrArg List.length h
    simp at hl
    exact hne hl.2
  change new.cost-old.cost≤ -(xs.length:Int)*(j:Int)+AFProject.pref W v-AFProject.pref W (v-j) at hcost
  obtain ⟨n,hn,hcost'⟩:=virtual_real_suffix vs ns va ha (old:=old) (new:=new) tr hz v j hj hb hrel
    hstation hws xs.length hw g hrows hpre hreal hcost opt (by dsimp [old];omega)
  exact ⟨e,he,heE,ys,hy,w,m,hr,hreal,hrel,hpark,n,hn,by dsimp [new,old] at hcost';omega⟩


abbrev stock:=AFFixed.stock
theorem exactPrefix_construct {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t)
    (ha:2≤t.a) (hl:1≤t.l) (hk:4≤stock t) (hb:0<u.b)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (stock t))
    (cost:Int) (e:Entry) (he:feasible e (xs.map Prod.fst) (stock t) u.b)
    (hprice:(t.a≤e.state.a∧rowBase e (xs.map Prod.fst) u.b≤rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b) ∨
      rowBase e (xs.map Prod.fst) u.b+4≤rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b)
:
    ∃ ys:List (Layer×Pick), ys.map Prod.fst=xs.map Prod.fst ∧ quota ys ∧
      baseFee 0 ys=centerFee 0 (xs.map Prod.fst)+AFProject.pref (priceList 0 (xs.map Prod.fst)) (mass e (xs.map Prod.fst) u.b).toNat ∧
      ∃ w m, AFFixed.SatRun e.state ys w m∧
        w.b=u.b∧stock w=stock u∧u.a≤w.a∧
        (∃ q j flags, ((xs.length:Int)≤reach S (stock t) (stock t-1) q) ∧
          (∀ i<q,¬(xs.length:Int)≤reach S (stock t) (stock t-1) i) ∧
          q≤j∧j≤q+3∧realCount S (stock t) e.state.a j∧stopCount flags=j∧
          oldModes ys=flags∧w.a=reach S (stock t) e.state.a j-xs.length) ∧
        e.cost+m≤cost+c := by
  let rs:=xs.map Prod.fst
  let k:=stock t
  let m₀:=mass e rs u.b
  let r₀:=stopCount (oldModes xs)
  change (t.a≤e.state.a∧rowBase e rs u.b≤rowBase ⟨t,cost⟩ rs u.b)∨rowBase e rs u.b+4≤rowBase ⟨t,cost⟩ rs u.b at hprice
  obtain ⟨hev,hek,hea,hec,hm0,hmcap⟩:=he
  change stock e.state=k at hek
  change e.state.a≤k-1 at hec
  change 0≤m₀ at hm0
  change m₀≤(priceList 0 rs).length at hmcap
  have hnat:(m₀.toNat:Int)=m₀:=by omega
  have hmcap':m₀.toNat≤(priceList 0 rs).length:=by omega
  obtain ⟨alloc,hrows,hquota,hcount,hbase⟩:=choose_supply 0 rs m₀.toNat hs hmcap'
  have hS':S.pos=stationCoords 0 alloc:=by rw [hS];exact stationCoords_rows 0 xs alloc hrows.symm
  have hlen:alloc.length=xs.length:=by have h:=congrArg List.length hrows;simpa [rs] using h
  have hnt:∀ q∈alloc,q.1.terminal=false:=by
    intro q hq
    have hr:q.1∈rs:=by rw [←hrows];exact List.mem_map.mpr ⟨q,hq,rfl⟩
    obtain ⟨rp,hrp,heq⟩:=List.mem_map.mp hr
    rw [←heq]
    exact sat_all_nonterminal h rp hrp
  have hmass:=total_paid_count alloc
  rw [hrows,hcount,hnat] at hmass
  have hmeq:m₀=e.state.b-centerCount rs-u.b:=rfl
  have hmass':AFFixed.totalPaid alloc=e.state.b-u.b:=by omega
  have hpos:AFFixed.totalPaid alloc<e.state.b:=by omega
  have hbound:=actual_greedy_bound (original_avail_plan h) S hS
  change u.a+(xs.length:Int)≤reach S k t.a r₀ at hbound
  have hcap:t.a≤k-1:=by dsimp [k];unfold stock AFFixed.stock;omega
  have hu:0≤u.a:=(sat_run_valid h hv).1
  have hmax:=reach_a_mono S k t.a (k-1) hcap r₀
  have hmaxfeas:(xs.length:Int)≤reach S k (k-1) r₀:=by omega
  have hend:S.last<(xs.length:Int):=by
    have h:=S.last_mem
    rw [hS] at h
    simpa using (stationCoords_bounds xs 0 S.last h).2
  obtain ⟨q,hq₀,hq,hqmin⟩:=least_exists_below (fun j=>(xs.length:Int)≤reach S k (k-1) j) r₀ hmaxfeas
  -- First obtain a symbolic parking count that balances the price gap.
  have hcand:∃ j₀,realCount S k e.state.a j₀ ∧ reach S k t.a r₀≤reach S k e.state.a j₀ ∧
      rowBase e rs u.b+4*(j₀:Int)≤rowBase ⟨t,cost⟩ rs u.b+4*(r₀:Int):=by
    rcases hprice with ⟨ham,hpr⟩|hpr
    · have hm:=reach_a_mono S k t.a e.state.a ham r₀
      obtain ⟨j,hj,hreal,heq⟩:=compress_real_count S k e.state.a (by omega) r₀
      exact ⟨j,hreal,by omega,by omega⟩
    · obtain ⟨j,hj,hreal,hr⟩:=one_extra_parking S k t.a e.state.a hk hcap hea r₀
      exact ⟨j,hreal,hr,by omega⟩
  obtain ⟨j₀,hjreal,hjreach,hjprice⟩:=hcand
  have hjfeas:(xs.length:Int)≤reach S k e.state.a j₀:=by omega
  obtain ⟨j,hqj,hj3,hjj,hreal,hreach⟩:=four_candidates S k e.state.a xs.length hk hea hec hgap hend j₀ hjfeas q hq hqmin
  have hfeas:(alloc.length:Int)≤reach S k e.state.a j:=by rw [hlen];omega
  obtain ⟨flags,hplan,hcnt⟩:=greedy_actual_plan S k e.state.a hk hea hgap alloc hS' hnt j hreal hfeas
  have hplan':AvailPlan (stock e.state) e.state.a alloc flags
      (reach S k e.state.a j-alloc.length):=by rwa [hek]
  obtain ⟨w,m,hr,haw,hbw,hkw,hcost⟩:=construct_sat hev hquota hpos hplan'
  have hnewb:w.b=u.b:=by omega
  change stock w=stock e.state at hkw
  have hnewk:stock w=stock u:=by
    have hh:=(AFFixed.fixed_prefix t u xs c h).1
    change stock u=stock t at hh
    omega
  have hmore:u.a≤w.a:=by rw [hlen] at haw;omega
  let ys:=picks alloc flags
  have hys:ys.map Prod.fst=rs:=(picks_layers hplan).trans hrows
  have hyq:quota ys:=sat_quota hr
  have hbase':baseFee 0 ys=baseFee 0 alloc:=baseFee_picks hplan 0
  have holdbase:=supply_lower 0 xs (sat_quota h) hs
  change centerFee 0 rs+AFProject.pref (priceList 0 rs) (sideCount xs)≤baseFee 0 xs at holdbase
  have hmassold:=old_mass_eq h cost
  change mass ⟨t,cost⟩ rs u.b=sideCount xs at hmassold
  have hmassold':(mass ⟨t,cost⟩ rs u.b).toNat=sideCount xs:=by omega
  have holdcost:=sat_original_cost h
  have hnewprice:rowBase e rs u.b+4*(j:Int)≤rowBase ⟨t,cost⟩ rs u.b+4*(r₀:Int):=by omega
  change e.cost+AFProject.pref (priceList 0 rs) m₀.toNat+4*(j:Int)≤
    cost+AFProject.pref (priceList 0 rs) (mass ⟨t,cost⟩ rs u.b).toNat+4*(r₀:Int) at hnewprice
  rw [hmassold'] at hnewprice
  change m=(alloc.length:Int)*(stock e.state+w.b)+baseFee 0 alloc+4*stopCount flags at hcost
  rw [hlen,hek,hnewb,hbase,hcnt] at hcost
  change m=(xs.length:Int)*(stock t+u.b)+(centerFee 0 rs+AFProject.pref (priceList 0 rs) m₀.toNat)+4*(j:Int) at hcost
  change c=(xs.length:Int)*(stock t+u.b)+baseFee 0 xs+4*(r₀:Int) at holdcost
  refine ⟨ys,hys,hyq,by rw [hbase'];exact hbase,w,m,hr,hnewb,hnewk,hmore,
    ⟨q,j,flags,hq,hqmin,hqj,hj3,hreal,hcnt,picks_modes hplan,by simpa [hlen] using haw⟩,?_⟩
  omega


def exactScore (R:Int) (rs:List Layer) (b:Int) (e:Entry):Int :=
  e.cost+AFProject.price R (priceList 0 rs) (mass e rs b)

theorem exact_invalid_penalty (R:Int) (G:List Int) (m:Int) (hR:0≤R)
    (hG:∀ z∈G,0≤z) (bad:¬(0≤m∧m≤G.length)):
    R≤AFProject.price R G m := by
  by_cases hneg:m<0
  · rw [AFProject.price_lo R G _ (by omega),Int.neg_mul,←Int.mul_neg]
    have hh:=Int.mul_le_mul_of_nonneg_left (show 1≤ -m by omega) hR
    simpa using hh
  · have hhi:(G.length:Int)<m:=by omega
    rw [AFProject.price_hi R G _ (by omega)]
    have sum_nonneg (L:List Int) (hh:∀ z∈L,0≤z):0≤L.sum:=by
      induction L with
      | nil=>simp
      | cons z L ih=>
        have hz:=hh z (by simp)
        have htail:=ih (fun y hy=>hh y (by simp [hy]))
        change 0≤z+L.sum
        omega
    have hsum:=sum_nonneg G hG
    have hfee:0≤AFProject.pref G G.length:=by simpa [AFProject.pref] using hsum
    have hh:=Int.mul_le_mul_of_nonneg_left (show 1≤m-G.length by omega) hR
    simp at hh
    omega

-- Exact row with finite extended slope, selected by actual four-tier
-- output rather than prefiltering illegitimate columns. The penalty
-- ensures selected real mass, and the resulting inbox entry's actual
-- cost is no higher than the original physical prefix.
theorem selected_exact_handoff {T:RootedTree} {s:Nat} {A:Holes}
    {pre:List Layer} {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t) (ha:2≤t.a) (hl:1≤t.l)
    (hk:4≤stock t) (hb:0<u.b) (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (stock t))
    (R:Int) (hR:0≤R) (hG:∀ z∈priceList 0 (xs.map Prod.fst),0≤z)
    (cost:Int) (E emitted:List Entry) (hold:⟨t,cost⟩∈E)
    (hE:∀ e∈E,InputOK (stock t) e)
    (hReal:∀ e∈E,RealEntry T s A pre e)
    (hsel:SelectFour E emitted (exactScore R (xs.map Prod.fst) u.b))
    (penalty:rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b<R)
    {post:List Layer} {tail:Int} (g:Run u post tail):
    ∃ e∈emitted,e∈E∧∃ ys:List (Layer×Pick),ys.map Prod.fst=xs.map Prod.fst∧
      ∃ w m,AFFixed.SatRun e.state ys w m∧
      RealEntry T s A (pre++xs.map Prod.fst) ⟨w,e.cost+m⟩∧
      w.b=u.b∧stock w=stock u∧u.a≤w.a∧
      (∃ q j flags, (xs.length:Int)≤reach S (stock t) (stock t-1) q∧
        (∀ i<q,¬(xs.length:Int)≤reach S (stock t) (stock t-1) i)∧
        q≤j∧j≤q+3∧realCount S (stock t) e.state.a j∧ stopCount flags=j∧
        oldModes ys=flags∧w.a=reach S (stock t) e.state.a j-xs.length) ∧
      ∃ n,Run w post n∧e.cost+m+n≤cost+c+tail := by
  let rs:=xs.map Prod.fst
  let old:Entry:=⟨t,cost⟩
  let ref:=rowBase old rs u.b
  let score:=exactScore R rs u.b
  obtain ⟨_,_,_,_,hlo,hhi⟩:=old_feasible h hv ha hl cost
  have hscore:score old≤ref:=by
    dsimp [score,exactScore,ref,rowBase]
    rw [AFProject.price_inside R _ _ hlo hhi]
    exact Int.le_refl _
  obtain ⟨e,he,heE,hprice,hev⟩:=select_four_exchange E emitted score hsel old hold ref hscore
  have eOK:=hE e heE
  have hmass:0≤mass e rs u.b∧mass e rs u.b≤(priceList 0 rs).length:=by
    classical
    by_cases he':0≤mass e rs u.b∧mass e rs u.b≤(priceList 0 rs).length
    · exact he'
    · have hp:=exact_invalid_penalty R (priceList 0 rs) (mass e rs u.b) hR hG he'
      have hecost:=eOK.2.2.2.2
      change e.cost+AFProject.price R (priceList 0 rs) (mass e rs u.b)≤ref at hev
      change ref<R at penalty
      omega
  have hscore':score e=rowBase e rs u.b:=by
    unfold score exactScore rowBase
    rw [AFProject.price_inside R _ _ hmass.1 hmass.2]
  rw [hscore'] at hprice
  have hef:feasible e rs (stock t) u.b:=⟨eOK.1,eOK.2.1,eOK.2.2.1,eOK.2.2.2.1,hmass.1,hmass.2⟩
  obtain ⟨ys,hy,hquota,hbase,w,m,hr,hb',hk',ha',hpark,hcost⟩:=exactPrefix_construct h hv ha hl hk hb hs S hS hgap cost e hef hprice
  have hreal:=real_entry_append_sat (hReal e heE) hr
  rw [hy] at hreal
  have hdom:Dom w u:=by
    unfold Dom P2775Temporal.AFBridge.net
    unfold stock AFFixed.stock at hk'
    exact ⟨by omega,by omega,by omega⟩
  have hw:=sat_run_valid hr eOK.1
  obtain ⟨n,hn,hg⟩:=greedy_complete g hw hdom
  exact ⟨e,he,heE,ys,hy,w,m,hr,hreal,hb',hk',ha',hpark,n,greedy_sound hg,by omega⟩

end AFVirtualHandoff
#print axioms AFVirtualHandoff.selected_virtual_handoff

#print axioms AFVirtualHandoff.exactPrefix_construct

#print axioms AFVirtualHandoff.exact_invalid_penalty
#print axioms AFVirtualHandoff.selected_exact_handoff

