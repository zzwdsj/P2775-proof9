import AFParkCoords
namespace AFPrice
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFParking AFParkGreedy AFParkCoords
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut
abbrev stock:=AFFixed.stock

def baseFee (pos:Int):List (Layer×Pick)→Int
  | []=>0
  | (r,p)::xs=>pos*AFFixed.paid r p+(r.side.take p.m).sum+baseFee (pos+1) xs

def quota (xs:List (Layer×Pick)):Prop:=∀ q∈xs,q.2.give=0∧q.2.m≤q.1.side.length

theorem paid_nonneg (xs:List (Layer×Pick)):0≤AFFixed.totalPaid xs := by
  induction xs with
  | nil=>simp [AFFixed.totalPaid]
  | cons q xs ih=>obtain ⟨r,p⟩:=q;simp [AFFixed.totalPaid,AFFixed.paid];omega

theorem make_sat_step {r:Layer} {v:State} {p:Pick}
    (hv:Valid v) (hg:p.give=0) (hm:p.m≤r.side.length)
    (hpos:AFFixed.paid r p<v.b)
    (z:Bool) (ha:1+(mode z:Int)≤v.a) (hc:mode z≤r.canStop) (ht:r.terminal=false):
    AFFixed.Saturated r v (repick p z) ∧
      (out r v (repick p z) (greedy r v (repick p z))).a=stepAvail (stock v) v.a z ∧
      (out r v (repick p z) (greedy r v (repick p z))).b=v.b-AFFixed.paid r p ∧
      stock (out r v (repick p z) (greedy r v (repick p z)))=stock v := by
  have hpaid:((r.realHole.toNat:Int)+p.m)<v.b:=hpos
  have hbit:mode z≤1:=by cases z <;> simp [mode]
  have hx:greedy r v (repick p z)=1+(mode z:Int):=by
    unfold greedy
    simp only [repick]
    have hnot:¬(mode z=1∧p.m>0∧v.b<(r.realHole.toNat:Int)+p.m):=by omega
    simp [hnot,Int.min_def]
    omega
  have gn:LegalAF r v (repick p z) (greedy r v (repick p z)):=by
    refine ⟨hv,hg,hm,hc,hbit,?_,?_,?_,?_,?_⟩
    · intro h;rw [ht] at h;contradiction
    · omega
    · omega
    · rw [hx];exact Int.le_refl _
    · simp [repick]
  have hb:balance r v (repick p z) (greedy r v (repick p z))=AFFixed.paid r p-v.b:=by
    unfold balance AFFixed.paid
    rw [hx]
    simp [repick]
    omega
  have hn:AFFixed.Saturated r v (repick p z):=by
    refine ⟨gn,hx,by simp [repick],?_⟩
    change 0<max 0 (-balance r v (repick p z) (greedy r v (repick p z)))
    rw [hb];omega
  have hfix:=AFFixed.fixed_step r v (repick p z) hn
  have hs:=sat_avail r v (repick p z) hn
  have he:decide ((repick p z).stop=1)=z:=by cases z <;> simp [repick,mode]
  rw [he] at hs
  exact ⟨hn,hs,hfix.2.1,hfix.1⟩

theorem picks_paid {k a A:Int} {xs:List (Layer×Pick)} {zs:List Bool}
    (plan:AvailPlan k a xs zs A):
    AFFixed.totalPaid (picks xs zs)=AFFixed.totalPaid xs := by
  induction plan with
  | nil=>rfl
  | cons _ _ _ _ ih=>simp [picks,AFFixed.totalPaid,AFFixed.paid,repick,ih]

theorem picks_length {k a A:Int} {xs:List (Layer×Pick)} {zs:List Bool}
    (plan:AvailPlan k a xs zs A):(picks xs zs).length=xs.length := by
  induction plan with
  | nil=>rfl
  | cons _ _ _ _ ih=>simp [picks,ih]

theorem absFee_repick {k a A:Int} {xs:List (Layer×Pick)} {zs:List Bool}
    (plan:AvailPlan k a xs zs A) (pos:Int):
    AFFixed.absFee pos (picks xs zs)=baseFee pos xs+4*stopCount zs := by
  induction plan generalizing pos with
  | nil=>simp [picks,AFFixed.absFee,baseFee,stopCount]
  | cons _ _ _ _ ih=>
    simp [picks,AFFixed.absFee,baseFee,stopCount,AFFixed.paid,AFFixed.charge,repick,ih,Int.natCast_add]
    omega

theorem absFee_original (xs:List (Layer×Pick)) (pos:Int)
    (h:∀ q∈xs,q.2.stop≤1):
    AFFixed.absFee pos xs=baseFee pos xs+4*stopCount (oldModes xs) := by
  induction xs generalizing pos with
  | nil=>simp [AFFixed.absFee,baseFee,stopCount,oldModes]
  | cons rp xs ih=>
    obtain ⟨r,p⟩:=rp
    have hbit:=h (r,p) (by simp)
    have ht:=ih (pos+1) (fun q hm=>h q (by simp [hm]))
    rw [oldCount_cons r p xs hbit]
    simp [AFFixed.absFee,baseFee,AFFixed.charge,ht,Int.natCast_add]
    omega

theorem actual_sat_bit {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c):∀ q∈xs,q.2.stop≤1 := by
  induction h with
  | nil=>simp
  | @cons t r p xs u n g h ih=>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact g.legal.bit
    · exact ih q hm

-- Positive-debt endpoint guarantees that every preceding row also has
-- positive debt (supplier mass nonnegative). Any legal quota choice and
-- actual feasible parking schedule is therefore constructible from scratch,
-- even for an entirely different incoming debt and supplier allocation.
theorem construct_sat {v:State} {xs:List (Layer×Pick)} {zs:List Bool} {A:Int}
    (hv:Valid v) (hquota:quota xs) (hpos:AFFixed.totalPaid xs<v.b)
    (plan:AvailPlan (stock v) v.a xs zs A):
    ∃ w c,AFFixed.SatRun v (picks xs zs) w c∧w.a=A∧
      w.b=v.b-AFFixed.totalPaid xs∧stock w=stock v∧
      c=(xs.length:Int)*(stock v+w.b)+baseFee 0 xs+4*stopCount zs := by
  have main:∃ w c,AFFixed.SatRun v (picks xs zs) w c∧w.a=A∧
      w.b=v.b-AFFixed.totalPaid xs∧stock w=stock v:=by
    generalize hk:stock v=k at plan
    generalize ha:v.a=a at plan
    induction plan generalizing v with
    | nil=>
      exact ⟨v,0,.nil,ha,by simp [AFFixed.totalPaid],hk⟩
    | @cons a r p z xs zs u hA hc ht htail ih=>
      obtain ⟨hg,hm⟩:=hquota (r,p) (by simp)
      have hmass:=paid_nonneg xs
      have hpos':AFFixed.paid r p<v.b:=by simp [AFFixed.totalPaid] at hpos;omega
      have hA':1+(mode z:Int)≤v.a:=by rwa [ha]
      obtain ⟨gn,han,hbn,hkn⟩:=make_sat_step hv hg hm hpos' z hA' hc ht
      let w:=out r v (repick p z) (greedy r v (repick p z))
      have hw:Valid w:=out_valid gn.legal
      have hk':stock w=k:=hkn.trans hk
      have ha':w.a=stepAvail k a z:=by change w.a=_ at han;rw [han,hk,ha]
      have hb':AFFixed.totalPaid xs<w.b:=by
        change w.b=v.b-AFFixed.paid r p at hbn
        change AFFixed.paid r p+AFFixed.totalPaid xs<v.b at hpos
        omega
      have hq':quota xs:=fun q hq=>hquota q (by simp [hq])
      obtain ⟨endp,c,hr,hua,hub,huk⟩:=ih hw hq' hb' hk' ha'
      refine ⟨endp,_,.cons gn hr,hua,?_,huk⟩
      change endp.b=v.b-(AFFixed.paid r p+AFFixed.totalPaid xs)
      change w.b=v.b-AFFixed.paid r p at hbn
      change endp.b=w.b-AFFixed.totalPaid xs at hub
      omega
  obtain ⟨w,c,hr,ha,hb,hk⟩:=main
  obtain ⟨hw,hb',hc⟩:=AFFixed.fixed_prefix v w (picks xs zs) c hr
  rw [picks_length plan,absFee_repick plan 0] at hc
  change c=(xs.length:Int)*(stock v+w.b)+(baseFee 0 xs+4*stopCount zs) at hc
  refine ⟨w,c,hr,ha,hb,hk,?_⟩
  omega

theorem sat_original_cost {v w:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun v xs w c):
    c=(xs.length:Int)*(stock v+w.b)+baseFee 0 xs+4*stopCount (oldModes xs) := by
  have hc:=(AFFixed.fixed_prefix v w xs c h).2.2
  rw [absFee_original xs 0 (actual_sat_bit h)] at hc
  change c=(xs.length:Int)*(stock v+w.b)+(baseFee 0 xs+4*stopCount (oldModes xs)) at hc
  omega

def sidePrices (i:Int) (r:Layer):List Int:=r.side.map (fun d:Nat=>i+(d:Int))
def priceList (i:Int):List Layer→List Int
  | []=>[]
  | r::rs=>AFProject.sortedMerge (sidePrices i r) (priceList (i+1) rs)
def centerCount : List Layer→Int
  | []=>0
  | r::rs=>r.realHole.toNat+centerCount rs
def centerFee (i:Int):List Layer→Int
  | []=>0
  | r::rs=>i*r.realHole.toNat+centerFee (i+1) rs
def sideCount : List (Layer×Pick)→Nat
  | []=>0
  | (_,p)::xs=>p.m+sideCount xs
def zeroPick (m:Nat):Pick:=⟨0,m,0,0,0⟩

theorem total_paid_count (xs:List (Layer×Pick)):
    AFFixed.totalPaid xs=centerCount (xs.map Prod.fst)+sideCount xs := by
  induction xs with
  | nil=>rfl
  | cons rp xs ih=>
    obtain ⟨r,p⟩:=rp
    simp [AFFixed.totalPaid,AFFixed.paid,centerCount,sideCount,ih,Int.natCast_add]
    omega

theorem sidePrices_length (i:Int) (r:Layer):(sidePrices i r).length=r.side.length := by simp [sidePrices]

theorem sidePrices_sorted (i:Int) (r:Layer) (h:r.side.Pairwise (·≤·)):
    (sidePrices i r).Pairwise (·≤·) := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (by intro a b hh;omega) h

theorem priceList_sorted (i:Int) (rs:List Layer) (h:∀ r∈rs,r.side.Pairwise (·≤·)):
    (priceList i rs).Pairwise (·≤·) := by
  induction rs generalizing i with
  | nil=>simp [priceList]
  | cons r rs ih=>
    exact AFProject.sortedMerge_order _ _ (sidePrices_sorted i r (h r (by simp)))
      (ih (i+1) (fun r hm=>h r (by simp [hm])))

theorem nat_map_prefix_sum (xs:List Nat) (i:Int) (m:Nat) (hm:m≤xs.length):
    AFProject.pref (xs.map (fun d:Nat=>i+(d:Int))) m=(xs.take m).sum+(m:Int)*i := by
  induction xs generalizing m with
  | nil=>
    have hh:m=0:=by simp at hm;omega
    subst m
    simp [AFProject.pref]
  | cons x xs ih=>
    cases m with
    | zero=>simp [AFProject.pref]
    | succ m=>
      have htail:m≤xs.length:=by simp at hm;omega
      simp [AFProject.pref_cons,List.take_succ_cons,ih m htail,Int.natCast_succ,Int.natCast_add,Int.add_mul]
      omega

theorem row_base_split (i:Int) (r:Layer) (p:Pick) (hm:p.m≤r.side.length):
    i*AFFixed.paid r p+(r.side.take p.m).sum =
      i*r.realHole.toNat+AFProject.pref (sidePrices i r) p.m := by
  rw [show AFProject.pref (sidePrices i r) p.m=(r.side.take p.m).sum+(p.m:Int)*i from nat_map_prefix_sum r.side i p.m hm]
  unfold AFFixed.paid
  rw [Int.mul_add,Int.mul_comm i (p.m:Int)]
  omega

-- Recover the exact global sorted-price prefix as an integral per-row
-- quota, never selecting a non-prefix subset within an individual station.
theorem choose_supply (i:Int) (rs:List Layer) (m:Nat)
    (hs:∀ r∈rs,r.side.Pairwise (·≤·)) (hm:m≤(priceList i rs).length):
    ∃ xs:List (Layer×Pick),xs.map Prod.fst=rs ∧ quota xs ∧
      sideCount xs=m ∧
      baseFee i xs=centerFee i rs+AFProject.pref (priceList i rs) m := by
  induction rs generalizing i m with
  | nil=>
    have h0:m=0:=by simp [priceList] at hm;omega
    exact ⟨[],rfl,by simp [quota],by simp [sideCount,h0],by simp [baseFee,centerFee,priceList,h0,AFProject.pref]⟩
  | cons r rs ih=>
    let G:=sidePrices i r
    let W:=priceList (i+1) rs
    have hG:=sidePrices_sorted i r (hs r (by simp))
    have hW:=priceList_sorted (i+1) rs (fun r hm=>hs r (by simp [hm]))
    have hcap:m≤G.length+W.length:=by
      change m≤(AFProject.sortedMerge G W).length at hm
      rwa [AFProject.sortedMerge_length] at hm
    let res:=AFProject.mergeTake m G W
    obtain ⟨hcnt,hg,hw,hc,hmin⟩:=AFProject.mergeTake_optimal G W m hG hW hcap
    change res.g+res.w=m at hcnt
    change res.g≤G.length at hg
    change res.w≤W.length at hw
    change res.cost=AFProject.pref G res.g+AFProject.pref W res.w at hc
    have hcost:res.cost=AFProject.pref (priceList i (r::rs)) m:=AFProject.mergeTake_cost G W m
    obtain ⟨xs,hrows,hquota,hcount,hbase⟩:=ih (i+1) res.w (fun r hm=>hs r (by simp [hm])) hw
    let p:=zeroPick res.g
    have hgm:res.g≤r.side.length:=by change res.g≤(sidePrices i r).length at hg;rwa [sidePrices_length] at hg
    refine ⟨(r,p)::xs,by simp [hrows],?_,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hm
      · exact ⟨rfl,hgm⟩
      · exact hquota q hm
    · change res.g+sideCount xs=m
      omega
    · have hsplit:=row_base_split i r p hgm
      change i*AFFixed.paid r p+(r.side.take p.m).sum=i*r.realHole.toNat+AFProject.pref G res.g at hsplit
      change i*AFFixed.paid r p+(r.side.take p.m).sum+baseFee (i+1) xs=
        i*r.realHole.toNat+centerFee (i+1) rs+AFProject.pref (priceList i (r::rs)) m
      change baseFee (i+1) xs=centerFee (i+1) rs+AFProject.pref W res.w at hbase
      omega

theorem quota_count_cap (i:Int) (xs:List (Layer×Pick)) (hq:quota xs):
    sideCount xs≤(priceList i (xs.map Prod.fst)).length := by
  induction xs generalizing i with
  | nil=>simp [priceList,sideCount]
  | cons q xs ih=>
    obtain ⟨r,p⟩:=q
    have hm:=(hq (r,p) (by simp)).2
    have ht:=ih (i+1) (fun q hm=>hq q (by simp [hm]))
    simp [sideCount,priceList,AFProject.sortedMerge_length,sidePrices_length]
    change p.m≤r.side.length at hm
    omega

-- Global sorted-prefix cost is a lower bound for every legal supplier
-- allocation, including the original genuine saturated AF run.
theorem supply_lower (i:Int) (xs:List (Layer×Pick)) (hq:quota xs)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·)):
    centerFee i (xs.map Prod.fst)+AFProject.pref (priceList i (xs.map Prod.fst)) (sideCount xs)≤baseFee i xs := by
  induction xs generalizing i with
  | nil=>simp [centerFee,priceList,sideCount,baseFee,AFProject.pref]
  | cons rp xs ih=>
    obtain ⟨r,p⟩:=rp
    let G:=sidePrices i r
    let W:=priceList (i+1) (xs.map Prod.fst)
    have hG:=sidePrices_sorted i r (hs r (by simp))
    have hs':∀ q∈xs.map Prod.fst,q.side.Pairwise (·≤·):=by intro q hq;apply hs q;simpa using Or.inr hq
    have hW:=priceList_sorted (i+1) (xs.map Prod.fst) hs'
    have hquota':quota xs:=fun q hq'=>hq q (by simp [hq'])
    have htail:=ih (i+1) hquota' hs'
    have hm: p.m≤G.length:=by change p.m≤(sidePrices i r).length;rw [sidePrices_length];exact (hq (r,p) (by simp)).2
    have hn:sideCount xs≤W.length:=quota_count_cap (i+1) xs hquota'
    have hcap:p.m+sideCount xs≤G.length+W.length:=by omega
    let res:=AFProject.mergeTake (p.m+sideCount xs) G W
    have ho:=AFProject.mergeTake_optimal G W (p.m+sideCount xs) hG hW hcap
    have he:=ho.2.2.2.2 p.m (sideCount xs) rfl hm hn
    change res.cost≤AFProject.pref G p.m+AFProject.pref W (sideCount xs) at he
    have hcost:res.cost=AFProject.pref (AFProject.sortedMerge G W) (p.m+sideCount xs):=AFProject.mergeTake_cost G W _
    have hrow:=row_base_split i r p ((hq (r,p) (by simp)).2)
    change i*AFFixed.paid r p+(r.side.take p.m).sum=i*r.realHole.toNat+AFProject.pref G p.m at hrow
    change centerFee (i+1) (xs.map Prod.fst)+AFProject.pref W (sideCount xs)≤baseFee (i+1) xs at htail
    change i*r.realHole.toNat+centerFee (i+1) (xs.map Prod.fst)+AFProject.pref (AFProject.sortedMerge G W) (p.m+sideCount xs)≤
      i*AFFixed.paid r p+(r.side.take p.m).sum+baseFee (i+1) xs
    omega

theorem sat_quota {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c):quota xs := by
  induction h with
  | nil=>simp [quota]
  | @cons t r p xs u n g h ih=>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact ⟨g.legal.give,g.legal.capacity⟩
    · exact ih q hm

theorem stationCoords_rows (i:Int) (xs ys:List (Layer×Pick))
    (h:xs.map Prod.fst=ys.map Prod.fst):stationCoords i xs=stationCoords i ys := by
  induction xs generalizing ys i with
  | nil=>
    have he:ys=[]:=by
      cases ys <;> simp_all
    simp [he,stationCoords]
  | cons q xs ih=>
    obtain ⟨r,p⟩:=q
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      obtain ⟨r',p'⟩:=y
      have he:r=r'∧xs.map Prod.fst=ys.map Prod.fst:=by simpa using h
      obtain ⟨hr,hrest⟩:=he
      subst r'
      simp [stationCoords,ih (i+1) ys hrest]

structure Entry where
  state:State
  cost:Int

def mass (e:Entry) (rs:List Layer) (b:Int):Int:=e.state.b-centerCount rs-b
def rowBase (e:Entry) (rs:List Layer) (b:Int):Int:=
  e.cost+AFProject.pref (priceList 0 rs) (mass e rs b).toNat

def feasible (e:Entry) (rs:List Layer) (k b:Int):Prop:=
  Valid e.state ∧ stock e.state=k∧2≤e.state.a∧e.state.a≤k-1 ∧
  0≤mass e rs b ∧ mass e rs b≤(priceList 0 rs).length

theorem old_mass_eq {t u:State} {xs:List (Layer×Pick)} {c:Int} (h:AFFixed.SatRun t xs u c)
    (cost:Int):
    mass ⟨t,cost⟩ (xs.map Prod.fst) u.b=sideCount xs := by
  have hb:=(AFFixed.fixed_prefix t u xs c h).2.1
  have hp:=total_paid_count xs
  change t.b-centerCount (xs.map Prod.fst)-u.b=sideCount xs
  omega

theorem old_feasible {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t) (ha:2≤t.a) (hl:1≤t.l) (cost:Int):
    feasible ⟨t,cost⟩ (xs.map Prod.fst) (stock t) u.b := by
  have he:=old_mass_eq h cost
  have hc:=quota_count_cap 0 xs (sat_quota h)
  refine ⟨hv,rfl,ha,?_,?_,?_⟩
  · change t.a≤stock t-1;unfold stock AFFixed.stock;omega
  · omega
  · omega

-- Compare any two incoming rows. The global sorted supplier prefix at
-- the replacement row is physically realizable. If it has at least
-- the old immediate amount, same number of parks suffices; otherwise
-- at most one additional (four-move) park suffices. All subsequent
-- states admit the original continuation by true AF Dom.
theorem baseFee_picks {k a A:Int} {xs:List (Layer×Pick)} {zs:List Bool}

    (plan:AvailPlan k a xs zs A) (i:Int):baseFee i (picks xs zs)=baseFee i xs := by
  induction plan generalizing i with
  | nil=>rfl
  | cons _ _ _ _ ih=>simp [picks,baseFee,AFFixed.paid,repick,ih]

theorem picks_modes {k a A:Int} {xs:List (Layer×Pick)} {zs:List Bool}
    (plan:AvailPlan k a xs zs A):oldModes (picks xs zs)=zs := by
  induction plan with
  | nil=>rfl
  | @cons a r p z xs zs u ha hc ht htail ih=>
    cases z <;> simp [oldModes,picks,repick,mode] at ih ⊢ <;> exact ih

theorem price_exchange {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t)
    (ha:2≤t.a) (hl:1≤t.l) (hk:4≤stock t) (hb:0<u.b)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (stock t))
    (cost:Int) (e:Entry) (he:feasible e (xs.map Prod.fst) (stock t) u.b)
    (hprice:(t.a≤e.state.a∧rowBase e (xs.map Prod.fst) u.b≤rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b) ∨
      rowBase e (xs.map Prod.fst) u.b+4≤rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b)
    {rest:List Layer} {d:Int} (tail:Run u rest d):
    ∃ ys:List (Layer×Pick), ys.map Prod.fst=xs.map Prod.fst ∧ quota ys ∧
      baseFee 0 ys=centerFee 0 (xs.map Prod.fst)+AFProject.pref (priceList 0 (xs.map Prod.fst)) (mass e (xs.map Prod.fst) u.b).toNat ∧
      ∃ w m, AFFixed.SatRun e.state ys w m∧
        w.b=u.b∧stock w=stock u∧u.a≤w.a∧
        (∃ q j flags, ((xs.length:Int)≤reach S (stock t) (stock t-1) q) ∧
          (∀ i<q,¬(xs.length:Int)≤reach S (stock t) (stock t-1) i) ∧
          q≤j∧j≤q+3∧realCount S (stock t) e.state.a j∧stopCount flags=j∧
          oldModes ys=flags∧w.a=reach S (stock t) e.state.a j-xs.length) ∧
        (∃ n,Run e.state (xs.map Prod.fst++rest) n∧e.cost+n≤cost+c+d) := by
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
  have hnewk:stock w=stock u:=by
    have hh:=(AFFixed.fixed_prefix t u xs c h).1
    change stock u=stock t at hh
    omega
  have hmore:u.a≤w.a:=by rw [hlen] at haw;omega
  let ys:=picks alloc flags
  have hys:ys.map Prod.fst=rs:=(picks_layers hplan).trans hrows
  have hyq:quota ys:=sat_quota hr
  have hbase':baseFee 0 ys=baseFee 0 alloc:=baseFee_picks hplan 0
  have hdom:Dom w u:=by
    unfold Dom P2775Temporal.AFBridge.net
    unfold stock AFFixed.stock at hnewk
    exact ⟨by omega,by omega,by omega⟩
  have hvalid:=sat_run_valid hr hev
  obtain ⟨d',hd',gr⟩:=greedy_complete tail hvalid hdom
  have hfull:=sat_run_to_run hr (greedy_sound gr)
  change Run e.state (ys.map Prod.fst++rest) (m+d') at hfull
  rw [hys] at hfull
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
  rw [hlen,hek,hnewb,hbase,hcnt] at hcost
  change m=(xs.length:Int)*(stock t+u.b)+(centerFee 0 rs+AFProject.pref (priceList 0 rs) m₀.toNat)+4*(j:Int) at hcost
  change c=(xs.length:Int)*(stock t+u.b)+baseFee 0 xs+4*(r₀:Int) at holdcost
  refine ⟨ys,hys,hyq,by rw [hbase'];exact hbase,w,m,hr,hnewb,hnewk,hmore,
    ⟨q,j,flags,hq,hqmin,hqj,hj3,hreal,hcnt,picks_modes hplan,by simpa [hlen] using haw⟩,m+d',hfull,?_⟩
  omega

theorem finite_min {α:Type} (xs:List α) (f:α→Int) (hne:xs≠[]):
    ∃ e∈xs,∀ q∈xs,f e≤f q := by
  induction xs with
  | nil=>contradiction
  | cons e xs ih=>
    by_cases hx:xs=[]
    · rw [hx]
      exact ⟨e,by simp,by simp⟩
    · obtain ⟨q,hq,hmin⟩:=ih hx
      by_cases he:f e≤f q
      · refine ⟨e,by simp,?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl|hm
        · exact Int.le_refl _
        · exact Int.le_trans he (hmin r hm)
      · refine ⟨q,by simp [hq],?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl|hm
        · omega
        · exact hmin r hm

def isTier (E:List Entry) (rs:List Layer) (b M:Int) (delta:Nat) (e:Entry):Prop:=
  e∈E ∧ rowBase e rs b≤M+delta ∧
  ∀ f∈E,rowBase f rs b≤M+delta→f.state.a≤e.state.a

theorem tier_exists (E:List Entry) (rs:List Layer) (b M:Int) (δ:Nat)
    (emin:Entry) (hm:emin∈E) (hM:rowBase emin rs b=M):
    ∃ e,isTier E rs b M δ e := by
  let L:=E.filter (fun e=>decide (rowBase e rs b≤M+δ))
  have hmem:emin∈L:=by
    simp [L,hm,hM]
    omega
  have hne:L≠[]:=by intro h;rw [h] at hmem;contradiction
  obtain ⟨e,he,hmax⟩:=finite_min L (fun e=>-e.state.a) hne
  have he':e∈E∧rowBase e rs b≤M+δ:=by simpa [L] using he
  refine ⟨e,he'.1,he'.2,?_⟩
  intro f hf hprice
  have hf':f∈L:=by simp [L,hf,hprice]
  have hh:=hmax f hf'
  omega

-- Each true price tier has a witness. A solution from any incoming
-- row can be replaced by one of the four witnesses, using the original
-- row's own price excess if below four, otherwise the minimum tier.
theorem tier_four_sufficient (E:List Entry) (rs:List Layer) (b:Int) (old:Entry)
    (hOld:old∈E):
    ∃ emin∈E, (∀ f∈E,rowBase emin rs b≤rowBase f rs b) ∧
      ∃ δ≤3,∃ e,isTier E rs b (rowBase emin rs b) δ e ∧
      ((old.state.a≤e.state.a∧rowBase e rs b≤rowBase old rs b) ∨
        rowBase e rs b+4≤rowBase old rs b) := by
  have hn:E≠[]:=by intro h;rw [h] at hOld;contradiction
  obtain ⟨emin,hm,hmin⟩:=finite_min E (fun e=>rowBase e rs b) hn
  have hp:=hmin old hOld
  by_cases he:rowBase old rs b<rowBase emin rs b+4
  · let δ:Nat:=(rowBase old rs b-rowBase emin rs b).toNat
    have hδ:(δ:Int)=rowBase old rs b-rowBase emin rs b:=by dsimp [δ];omega
    have hδ3:δ≤3:=by omega
    obtain ⟨e,ht⟩:=tier_exists E rs b (rowBase emin rs b) δ emin hm rfl
    have hscore:rowBase e rs b≤rowBase old rs b:=by have h:=ht.2.1;omega
    have ha:=ht.2.2 old hOld (by omega)
    exact ⟨emin,hm,hmin,δ,hδ3,e,ht,.inl ⟨ha,hscore⟩⟩
  · obtain ⟨e,ht⟩:=tier_exists E rs b (rowBase emin rs b) 0 emin hm rfl
    have hscore:rowBase e rs b+4≤rowBase old rs b:=by have h:=ht.2.1;omega
    exact ⟨emin,hm,hmin,0,by omega,e,ht,.inr hscore⟩

-- Combined §4 theorem: for a genuine saturated prefix of an original AF
-- trace and any actual continuation, a price-tier representative (delta
-- <=3) and a real parking option (q..q+3) construct a legal suffix run
-- of no greater total cost. All supplier allocations are recovered.
theorem four_price_parking {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t)
    (ha:2≤t.a) (hl:1≤t.l) (hk:4≤stock t) (hb:0<u.b)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (stock t))
    (cost:Int) (E:List Entry) (hold:⟨t,cost⟩∈E)
    (hE:∀ e∈E,feasible e (xs.map Prod.fst) (stock t) u.b)
    {rest:List Layer} {d:Int} (tail:Run u rest d):
    ∃ emin∈E, (∀ f∈E,rowBase emin (xs.map Prod.fst) u.b≤rowBase f (xs.map Prod.fst) u.b) ∧
      ∃ δ≤3,∃ e,isTier E (xs.map Prod.fst) u.b (rowBase emin (xs.map Prod.fst) u.b) δ e ∧
      ∃ ys:List (Layer×Pick),ys.map Prod.fst=xs.map Prod.fst ∧ quota ys∧
      baseFee 0 ys=centerFee 0 (xs.map Prod.fst)+AFProject.pref (priceList 0 (xs.map Prod.fst)) (mass e (xs.map Prod.fst) u.b).toNat ∧
      ∃ w m,AFFixed.SatRun e.state ys w m∧w.b=u.b∧stock w=stock u∧u.a≤w.a∧
      (∃ q j, (xs.length:Int)≤reach S (stock t) (stock t-1) q∧
        (∀ i<q,¬(xs.length:Int)≤reach S (stock t) (stock t-1) i)∧
        q≤j∧j≤q+3∧realCount S (stock t) e.state.a j∧
        stopCount (oldModes ys)=j∧w.a=reach S (stock t) e.state.a j-xs.length)∧
      (∃ n,Run e.state (xs.map Prod.fst++rest) n∧e.cost+n≤cost+c+d) := by
  obtain ⟨emin,hm,hmin,δ,hδ,e,ht,hprice⟩:=tier_four_sufficient E (xs.map Prod.fst) u.b ⟨t,cost⟩ hold
  obtain ⟨ys,hy,hq,hbase,w,m,hr,hb',hk',ha',⟨q,j,flags,hq',hqmin,hqj,hj3,hreal,hcnt,hmode,haw⟩,n,hfull,hcost⟩:=
    price_exchange h hv ha hl hk hb hs S hS hgap cost e (hE e ht.1) hprice tail
  exact ⟨emin,hm,hmin,δ,hδ,e,ht,ys,hy,hq,hbase,w,m,hr,hb',hk',ha',
    ⟨q,j,hq',hqmin,hqj,hj3,hreal,by rw [hmode];exact hcnt,haw⟩,n,hfull,hcost⟩

end AFPrice
#print axioms AFPrice.paid_nonneg
#print axioms AFPrice.make_sat_step
#print axioms AFPrice.picks_paid
#print axioms AFPrice.picks_length
#print axioms AFPrice.absFee_repick
#print axioms AFPrice.absFee_original
#print axioms AFPrice.actual_sat_bit
#print axioms AFPrice.construct_sat
#print axioms AFPrice.sat_original_cost

#print axioms AFPrice.total_paid_count
#print axioms AFPrice.sidePrices_length
#print axioms AFPrice.sidePrices_sorted
#print axioms AFPrice.priceList_sorted
#print axioms AFPrice.nat_map_prefix_sum
#print axioms AFPrice.row_base_split
#print axioms AFPrice.choose_supply
#print axioms AFPrice.quota_count_cap
#print axioms AFPrice.supply_lower
#print axioms AFPrice.sat_quota
#print axioms AFPrice.stationCoords_rows
#print axioms AFPrice.old_mass_eq
#print axioms AFPrice.old_feasible
#print axioms AFPrice.price_exchange
#print axioms AFPrice.picks_modes
#print axioms AFPrice.baseFee_picks
#print axioms AFPrice.finite_min
#print axioms AFPrice.tier_exists
#print axioms AFPrice.tier_four_sufficient
#print axioms AFPrice.four_price_parking
