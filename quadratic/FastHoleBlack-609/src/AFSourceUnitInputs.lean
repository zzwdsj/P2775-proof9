import AFSourceOrdinaryMatch
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (layerRows LayerUnit)
open AFPhysicalCorridor AFOrdinaryPhysical AFOrdinaryComplete AFSparse AFSparseSource AFSparseKernel AFReadyDispatch
open AFPricePhysical AFMainLocal

theorem source_unit_fields {T:RootedTree} {s:Nat} {A:Holes} (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (i:Nat) (hi:i<L.units.length):
    let n:=T.vertices.length
    let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
    let u:=L.units[i]
    let tail:=layerRows (L.units.drop (i+1))++[L.terminal]
    a.J=u.station.side.length ∧ a.r=u.corridor.length ∧ a.H=H u.corridor ∧
    a.h0=(u.station.realHole.toNat:Int) ∧ a.midHoles=midH u.corridor tail ∧ a.midTasks=midT u.corridor tail ∧
    a.endHoles=endH tail ∧ a.endTasks=endT tail ∧ a.pref=prefixFee u.station ∧
    a.fee=chainFee u.corridor ∧ a.tri=AFPhysicalCorridor.tri := by
  dsimp only
  have h:=source_pref_exact vs va L eq i hi
  simp [sourceSite,midRemaining,sourceRemaining,source_unit_at L i hi,midH,midT,endH,endT,
    countTrue_layers,h,trueSiteFee,actualChainFee,AFPhysicalCorridor.chainFee,hs,trueTriangle,AFPhysicalCorridor.tri]
  constructor
  · unfold trueSiteFee
    rw [source_unit_at L i hi]
    rfl
  · rfl

theorem source_ordinary_inputs {T:RootedTree} {s:Nat} {A:Holes} (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (i:Nat) (hi:i<L.units.length) (fs:List Label)
    (all:inputCap T.vertices.length (sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle i).P fs)
    (cost:CostRange 0 (sourceCostLimit L i) fs) :
    let n:=T.vertices.length
    let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
    let u:=L.units[i]
    let rest:=L.units.drop (i+1)
    UnitInputs u rest L.terminal fs n a.P slope ∧
      exactSiteAfter a fs=unitDo u rest L.terminal fs slope := by
  let n:=T.vertices.length
  let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
  let u:=L.units[i]
  let rest:=L.units.drop (i+1)
  let tail:=layerRows rest++[L.terminal]
  have ag:a.good n:=source_site_good vs va L eq _ _ _ i hi
  obtain ⟨J,r,H0,h0,mh,mt,eh,et,pref,fee0,tri0⟩:=source_unit_fields vs va L eq i hi
  change a.J=u.station.side.length at J
  change a.r=u.corridor.length at r
  change a.H=H u.corridor at H0
  change a.h0=(u.station.realHole.toNat:Int) at h0
  change a.midHoles=midH u.corridor tail at mh
  change a.midTasks=midT u.corridor tail at mt
  change a.endHoles=endH tail at eh
  change a.endTasks=endT tail at et
  change a.pref=prefixFee u.station at pref
  change a.fee=chainFee u.corridor at fee0
  change a.tri=AFPhysicalCorridor.tri at tri0
  have lm:=source_unit_len_bound vs va L eq i hi
  have len:u.station.side.length≤1000:=Nat.le_trans lm.1 nmax
  have cr:u.corridor.length≤n:=lm.2
  have rowmem:=source_unit_row_mem L u (List.getElem_mem hi)
  rw [eq] at rowmem
  have depth:∀ d∈u.station.side,d≤1000:=fun d dm=>Nat.le_trans (source_row_depth_bound u.station rowmem d dm) nmax
  have sorted:=source_station_sorted vs va L eq i hi
  have mass:=layout_mass_1000 vs va nmax L eq
  have Rbound:sourceCostLimit L i≤48000000:=by
    have e:=prefix_weight_cap L mass i
    unfold sourceCostLimit
    omega
  have cap:CostRange 0 1000000000 fs:=by intro v vm;have e:=cost v vm;omega
  have ker:=station_kernels_source u.station fs (midH u.corridor tail) (midT u.corridor tail) sorted len depth cap
  let st:=stationDo u.station fs (midH u.corridor tail) (midT u.corridor tail) slope
  have st_eq:exactSiteStation a fs=st:=by
    unfold exactSiteStation siteStation
    rw [h0,J,mh,mt,pref]
    exact station_selector_match u.station fs _ _ ker
  have sb:=site_station_good n a fs (exactOrdinaryRule a.pref) ag all
  change DistinctKeys (exactSiteStation a fs) ∧
    (∀ v∈exactSiteStation a fs,Valid v.v) ∧
    (∀ v∈exactSiteStation a fs,key v.v≤(n:Int) ∧ v.v.b≤(n:Int)) ∧
    (∀ v∈exactSiteStation a fs,key v.v≤((a.P+a.J+3:Nat):Int) ∨ v.v.b≤((a.P+a.J+3:Nat):Int)) at sb
  have prefBound:∀ m,0≤m→m≤(a.J:Int)→0≤a.pref m∧a.pref m≤(n:Int)*a.J:=by
    intro m lo hi'
    rw [J] at hi' ⊢
    exact station_prefix_range L eq i hi m lo hi'
  have st_cost:=station_after_cost_bound fs a.h0 a.J a.midHoles a.midTasks n a.P a.pref (exactOrdinaryRule a.pref) all
    ⟨ag.1,ag.2.1⟩ ag.2.2.2.2.1 ag.2.2.2.1 0 (sourceCostLimit L i) cost prefBound
  change CostRange 0 (sourceCostLimit L i+4+(n:Int)*a.J+2*n) (exactSiteStation a fs) at st_cost
  rw [st_eq] at st_cost sb
  have chaincap:∀ v∈st,0≤chainFee u.corridor v∧chainFee u.corridor v≤2000000000:=by
    intro v vm
    have c:=st_cost v vm
    have k:=sb.2.1 v vm
    have b:=sb.2.2.1 v vm
    have z:=actual_chain_fee_bound n v (u.corridor.map Layer.realHole) k b.1 b.2 (by simpa using cr)
    change v.c≤chainFee u.corridor v∧chainFee u.corridor v≤v.c+3*(n:Int)*(u.corridor.map Layer.realHole).length at z
    rw [List.length_map] at z
    have jcap:a.J≤1000:=by rwa [J]
    have rr:u.corridor.length≤1000:=Nat.le_trans cr nmax
    have p:(n:Int)*a.J≤1000000:=by
      have z:=Nat.mul_le_mul nmax jcap
      change (n*a.J:Nat)≤1000000 at z
      have c:Int.ofNat (n*a.J)≤Int.ofNat 1000000:=Int.ofNat_le.mpr z
      change ((n*a.J:Nat):Int)≤(1000000:Int) at c
      rw [Int.natCast_mul] at c
      exact c
    have q:(n:Int)*u.corridor.length≤1000000:=by
      have z:=Nat.mul_le_mul nmax rr
      change (n*u.corridor.length:Nat)≤1000000 at z
      have c:Int.ofNat (n*u.corridor.length)≤Int.ofNat 1000000:=Int.ofNat_le.mpr z
      change ((n*u.corridor.length:Nat):Int)≤(1000000:Int) at c
      rw [Int.natCast_mul] at c
      exact c
    have nc:(n:Int)≤1000:=Int.ofNat_le.mpr nmax
    have mul:3*(n:Int)*u.corridor.length=3*((n:Int)*u.corridor.length):=Int.mul_assoc _ _ _
    rw [mul] at z
    omega
  have cker:=release_kernels_source u.corridor st (endH tail) (endT tail) (Nat.le_trans cr nmax) sb.2.1 chaincap
  refine ⟨⟨all,?_,?_,?_,?_,?_,L.terminalTrue,ker,cker⟩,?_⟩
  · intro x xm
    rcases List.mem_cons.mp xm with rfl|xm
    · exact L.unitsReal u (List.getElem_mem hi)
    · exact L.unitsReal x (List.mem_of_mem_drop xm)
  · rw [←mh]; exact ag.2.2.2.1
  · rw [←mt]; exact ag.2.2.2.2.1
  · rw [←eh]; exact ag.2.2.2.2.2.1
  · rw [←et]; exact ag.2.2.2.2.2.2
  · change exactSiteAfter a fs=ordinaryDo u.station u.corridor tail fs slope
    unfold exactSiteAfter ordinaryDo
    dsimp only
    rw [st_eq,r]
    change (if u.corridor.length=0 then st else _)=(if u.corridor.isEmpty then st else _)
    by_cases h:u.corridor=[]
    · simp [h]
    · have len:u.corridor.length≠0:=by intro e;exact h (List.length_eq_zero_iff.mp e)
      have emp:u.corridor.isEmpty=false:=by cases eq:u.corridor <;> simp_all
      rw [if_neg len]
      simp only [emp,Bool.false_eq_true,if_false]
      rw [H0,eh,et,fee0,tri0]
      exact corridor_selector_match u.corridor st _ _ cker

theorem event_exact_out (n:Nat) (xs:List SchedUnit) (wins:List Nat) (geom:Ticket→TicketGeometry)
    (i:Nat) (as:List SiteArgs) (f:List Label) (ws:List Bridge.Write)
    (e:StageEvent) (em:e∈causalEvents n xs wins geom i as f ws) :
    (∀ v∈e.kept,ordinaryKeep n xs wins e.index v=true) ∧
    ∃ a,as[e.index-i]?=some a ∧ e.out=exactSiteAfter a e.kept := by
  induction as generalizing i f ws with
  | nil=>simp [causalEvents,runCausalExact] at em
  | cons a as ih=>
    let h:=exactStageRecord n xs wins i a f (readInbox ws i)
    let back:=causalEvents n xs wins geom (i+1) as h.out (ws++computedWrites n xs [h] geom)
    change e∈h::back at em
    rcases List.mem_cons.mp em with rfl|m
    · refine ⟨fun v vm=>(List.mem_filter.mp vm).2,a,?_,rfl⟩
      change (a::as)[i-i]?=some a
      simp
    · obtain ⟨keep,b,eq,out⟩:=ih (i+1) h.out (ws++computedWrites n xs [h] geom) m
      have z:=exact_event_index_range n xs wins geom (i+1) as h.out (ws++computedWrites n xs [h] geom) e m
      refine ⟨keep,b,?_,out⟩
      rw [show e.index-i=e.index-(i+1)+1 by omega]
      simpa using eq

theorem source_event_cost {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L) :
    CostRange 0 (sourceCostLimit L e.index) e.kept := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let fs:=exactSourceInit G s A L
  have cap:trimCap n fs:=(exact_source_valid G vs ns va ha nmax L eq).1
  have cost:=true_initial_cost G vs ns va ha nmax L eq (exactOrdinaryRule trueLeadTriangle)
  change CostRange 0 (sourceCostLimit L 0) fs at cost
  have h:=exact_causal_all_cost vs va nmax L eq 0 L.units.length (by omega) fs cap cost [] (by simp [writesCap]) (by simp [WritesCost])
  have id:(List.range' 0 L.units.length).map (sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle)=trueSourceSites n L:=by
    simp [trueSourceSites,sourceSites,List.range_eq_range']
  dsimp only at h
  rw [id] at h
  change e∈(runCausalExact n xs wins geom 0 (trueSourceSites n L) fs []).map Prod.fst at em
  obtain ⟨p,pm,rfl⟩:=List.mem_map.mp em
  exact (h p pm).1

theorem source_event_ordinary {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L) :
    let n:=T.vertices.length
    let i:=e.index
    let h:i<L.units.length:=(exact_source_event_site G s A L e em).1
    let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
    UnitInputs L.units[i] (L.units.drop (i+1)) L.terminal e.kept n a.P slope ∧
    e.out=unitDo L.units[i] (L.units.drop (i+1)) L.terminal e.kept slope := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let fs:=exactSourceInit G s A L
  let i:=e.index
  let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
  have hi:i<L.units.length:=(exact_source_event_site G s A L e em).1
  have cap:trimCap n e.kept:=((exact_source_valid G vs ns va ha nmax L eq).2.2 e em).1
  have h:=event_exact_out n xs wins geom 0 (trueSourceSites n L) fs [] e em
  obtain ⟨b,be,oe⟩:=h.2
  change (trueSourceSites n L)[e.index-0]?=some b at be
  have hi':e.index<L.units.length:=hi
  simp [trueSourceSites,sourceSites,List.getElem?_map,List.getElem?_range hi'] at be
  have out:e.out=exactSiteAfter a e.kept:=by
    rw [oe,←be]
  have len:wins.length=xs.length:=by simp [wins,xs,layoutWins,window_length,layout_schedule_length]
  have li:i<xs.length:=by rw [layout_schedule_length]; exact hi
  have all:inputCap n a.P e.kept:=by
    refine ⟨fun v vm=>(cap v vm).1,fun v vm=>(cap v vm).2,?_⟩
    intro v vm
    have c:=cap v vm
    have z:=keep_actual_band n xs wins len i li v c.1 c.2.1 c.2.2 (h.1 v vm)
    rw [source_site_width n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i hi]
    exact z
  have q:=source_ordinary_inputs vs va nmax L eq i hi e.kept all (source_event_cost G vs ns va ha nmax L eq e em)
  exact ⟨q.1,out.trans q.2⟩

#print axioms event_exact_out
#print axioms source_event_cost
#print axioms source_event_ordinary
#print axioms source_unit_fields
#print axioms source_ordinary_inputs
end P2775Temporal.AFBridge