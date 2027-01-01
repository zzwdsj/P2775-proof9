import AFParamRequest
namespace AFParamEmit
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy AFHighActual AFParkingCover AFHighCover
theorem emit_sat_real {T:RootedTree} {s:Nat} {A:Holes} {pre whole rs post:List Layer}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (haS:A s=true)
    (C B:Nat) (cc:OptimalCappedBudget.cap G ⟨s,A⟩≤C) (opt:TeachingOptFilter.Opt T ⟨s,A⟩ B)
    (shape:(pre++rs)++post=Scan.rows T s A)
    {b:Bridge.Batch} {i:Nat} {W:List Int}
    (arr:Bridge.Arrays b) (lay:Bridge.Layout b (site whole))
    (init:∀ j,j<b.m→RealEntry T s A pre (entry (b.f j)))
    (hm:RowMatch (b.ask i) rs W) (hp:ExactParkSource whole b.park (b.ask i))
    (htake:rs=whole.take (b.ask i).d.toNat)
    (sort:∀ r∈rs,r.side.Pairwise (·≤·))
    (holes:(b.ask i).holes=min (C:Int) ((post.map holes).sum))
    (tasks:(b.ask i).tasks=min (C:Int) ((post.map targets).sum))
    {e:Entry} (he:e∈emitted b i)
    (eok:InputOK b.park.k e)
    {w:State} {ys:List (Layer×Pick)} {c:Int}
    (tr:AFFixed.SatRun e.state ys w c) (hrows:ys.map Prod.fst=rs)
    (hh:∀ j,(i,j)∈(Bridge.selected b).calls→entry (b.f j)=e→w.b=(b.ask i).u-Bridge.back (b.ask i) (b.f j))
    {q t:Nat}
    (hq:(rs.length:Int)≤reach hp.localS b.park.k (b.park.k-1) q)
    (hmin:∀ j<q,¬(rs.length:Int)≤reach hp.localS b.park.k (b.park.k-1) j)
    (hqt:q≤t) (ht4:t≤q+3)
    (hcount:realCount hp.localS b.park.k e.state.a t)
    (hc:stopCount (oldModes ys)=t)
    (hav:w.a=reach hp.localS b.park.k e.state.a t-rs.length)
    {n:Int} (tail:Run w post n) (bound:e.cost+c+n+T.dep s≤(B:Int)):
    ∃ z∈Bridge.writes b,z.dst=b.l+(b.ask i).i∧
      (entry z.state).state=w∧(entry z.state).cost≤e.cost+c∧
      RealEntry T s A (pre++rs) (entry z.state)∧Run (entry z.state).state post n:=by
  obtain ⟨j,hj,heq⟩:=emitted_index he
  have eok':InputOK b.park.k (entry (b.f j)):=by rwa [heq]
  have stok:b.park.k=(b.f j).a+(b.f j).l:=eok'.2.1.symm
  have ha:2≤(b.f j).a:=eok'.2.2.1
  have hak:(b.f j).a<b.park.k:=by
    have hll:(b.f j).a≤b.park.k-1:=eok'.2.2.2.1
    omega
  rw [←heq] at tr hcount hav
  have qr:(b.ask i).d≤reach hp.localS b.park.k (b.park.k-1) q:=by rwa [hm.d]
  have mn:∀ j<q,¬(b.ask i).d≤reach hp.localS b.park.k (b.park.k-1) j:=by rwa [hm.d]
  have hr:(b.ask i).d≤reach hp.localS b.park.k (b.f j).a t:=by
    have hValid:Valid w:=AFParking.sat_run_valid tr eok'.1
    have hn:=hValid.1
    rw [hm.d]
    change w.a=reach hp.localS b.park.k (b.f j).a t-rs.length at hav
    omega
  obtain ⟨permit,av⟩:=parking_cover hp (b.f j).a ha hak qr mn hqt ht4 hcount hr
  have permit':Bridge.Permitted b.park (b.ask i) (b.f j).a (stopCount (oldModes ys)):=by rwa [hc]
  have avail:w.a=Bridge.avail b.park (b.ask i) (b.f j).a (stopCount (oldModes ys)):=by
    rw [hc,av,hm.d]
    exact hav
  obtain ⟨_,_,_,top⟩:=(Bridge.selection (Bridge.from_arrays arr)).sound i j hj
  have realPre:=AFVirtualPhysical.real_entry_append_sat (init j top.1) tr
  have rr:RealEntry T s A (pre++rs) ⟨w,(entry (b.f j)).cost+c⟩:=by rwa [hrows] at realPre
  have le:(entry (b.f j)).cost+c+n+T.dep s≤(B:Int):=by rw [heq];exact bound
  have cap:=AFUniversalResult.real_entry_optimal_cap (W:=⟨s,A⟩) G vs ns va haS shape rr tail le opt
  have vld:=AFParking.sat_run_valid tr eok'.1
  unfold Valid at vld
  have capB:w.b≤(b.ask i).holes:=by
    rw [holes]
    have h:=AFSparseCorridor.run_debt_capacity tail
    change w.a.toNat+w.l.toNat≤_ ∧ w.b.toNat≤_ at cap
    simp only [Int.le_min]
    omega
  have capK:AFPrice.stock w≤(b.ask i).tasks:=by
    rw [tasks]
    have h:=AFZeroSmall.run_stock_capacity tail
    change w.a.toNat+w.l.toNat≤_ ∧ w.b.toNat≤_ at cap
    change w.a+w.l≤_
    unfold key at h
    simp only [Int.le_min]
    omega
  obtain ⟨z,hz,hs,hd,hst,hprice⟩:=actual_write_of_sat hm hj tr hrows sort stok (hh j hj heq) capB capK permit' avail
  have hreal:=source_batch_real arr lay init hz
  rw [hs] at hreal
  change 0≤(b.ask i).d∧RealEntry T s A (pre++whole.take (b.ask i).d.toNat) (entry z.state) at hreal
  have hreal':RealEntry T s A (pre++rs) (entry z.state):=by rw [htake];exact hreal.2
  rw [heq] at hprice
  refine ⟨z,hz,hd,hst,hprice,hreal',?_⟩
  rwa [hst]

#print axioms emit_sat_real
end AFParamEmit

