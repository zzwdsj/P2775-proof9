import AFSegmentCostBound
namespace P2775Temporal.AFBridge

open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan
open AFZeroSmall (LayerUnit layerRows)

def prefixWeight (L : AFSourceLayout.Layout) (i : Nat) := ((L.units.take i).map LayerUnit.weight).sum
def sourceCostLimit (L : AFSourceLayout.Layout) (i : Nat) : Int := 44000000+4000*(prefixWeight L i:Int)

theorem source_prefix_mass_eq (us : List LayerUnit) (term : Layer) (R i : Nat) (hi:i≤us.length) :
    slicePrefixMass (sourceSlice us term R) i=((us.take i).map LayerUnit.weight).sum := by
  unfold slicePrefixMass
  change sourcePos us i-sourcePos us 0+Rows.sideCount (sourceSlice us term R) i=_
  rw [source_side_count us term R i hi,unit_mass_split]
  simp [sourcePos,layerRows]

theorem take_prefix_append_slice {α : Type} (xs : List α) (l i : Nat) :
    xs.take (l+i)=xs.take l++(xs.drop l).take i := by
  induction l generalizing xs with
  | zero=>simp
  | succ l ih=>
    cases xs with
    | nil=>simp
    | cons x xs=>
      rw [show l+1+i=l+i+1 by omega,List.take_succ_cons,List.take_succ_cons,List.drop_succ_cons,ih]
      rfl

theorem ticket_prefix_mass_eq (L : AFSourceLayout.Layout) (t : Ticket) (i : Nat)
    (hi:t.2.2.1+i≤L.units.length) :
    prefixWeight L (t.2.2.1+i)=prefixWeight L t.2.2.1+slicePrefixMass (layoutSlice L t) i := by
  unfold prefixWeight layoutSlice
  rw [source_prefix_mass_eq _ _ _ _ (by simp;omega),take_prefix_append_slice,List.map_append,Scan.Phys.sum_append]

theorem prefix_weight_step (L : AFSourceLayout.Layout) (i : Nat) (hi:i<L.units.length) :
    prefixWeight L (i+1)=prefixWeight L i+L.units[i].weight := by
  unfold prefixWeight
  rw [List.take_succ_eq_append_getElem hi,List.map_append,Scan.Phys.sum_append]
  simp

theorem prefix_weight_cap {n : Nat} (L : AFSourceLayout.Layout) (m:(L.units.map LayerUnit.weight).sum≤n) (i : Nat) :
    prefixWeight L i≤n :=
  Nat.le_trans (sublist_nat_sum ((List.take_sublist i L.units).map LayerUnit.weight)) m

theorem costlimit_word (L : AFSourceLayout.Layout) (m:(L.units.map LayerUnit.weight).sum≤1000)
    (i : Nat) (v : Int) (cap:0≤v ∧ v≤sourceCostLimit L i) : Bridge.Word v := by
  have e:=prefix_weight_cap L m i
  unfold sourceCostLimit at cap
  unfold Bridge.Word
  omega

def trueSiteFee (L : AFSourceLayout.Layout) (i : Nat) (v : Label) :=
  actualChainFee v ((sourceUnitAt L i).corridor.map Layer.realHole)
def trueTriangle (i : Nat) (q : Int) : Int := q*(q+1)/2
def trueSourceSites (n : Nat) (L : AFSourceLayout.Layout) :=
  sourceSites n L (trueStationPrefix L) (trueSiteFee L) trueTriangle

def trueLeadFee (L : AFSourceLayout.Layout) (v : Label) :=
  actualChainFee v (L.leading.map Layer.realHole)
def trueLeadTriangle (q : Int) : Int := trueTriangle 0 q

theorem source_site_cost_bound {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=P2775Temporal.Scan.rows T s A)
    (i : Nat) (hi:i<L.units.length) (fs : List Label) (sel : SelectorRule)
    (all:inputCap T.vertices.length
       (sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle i).P fs)
    (cap:CostRange 0 (sourceCostLimit L i) fs) :
    CostRange 0 (sourceCostLimit L (i+1))
      (siteAfter (sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle i) fs sel) := by
  let n:=T.vertices.length
  let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
  let st:=siteStation a fs sel
  let maxst:=sourceCostLimit L i+4+(n:Int)*a.J+2*n
  have ag:a.good n:=source_site_good vs va L eq _ _ _ i hi
  have pref:∀ m,0≤m→m≤(a.J:Int)→0≤a.pref m ∧ a.pref m≤(n:Int)*a.J := by
    intro m ml mh
    change m≤((sourceUnitAt L i).station.side.length:Int) at mh
    rw [source_unit_at L i hi] at mh
    have z:=station_prefix_range L eq i hi m ml mh
    change 0≤trueStationPrefix L i m ∧ trueStationPrefix L i m≤(n:Int)*(sourceUnitAt L i).station.side.length
    rw [source_unit_at L i hi]
    exact z

  have sc:CostRange 0 maxst st :=
    station_after_cost_bound fs a.h0 a.J a.midHoles a.midTasks n a.P a.pref sel all
      ⟨ag.1,ag.2.1⟩ ag.2.2.2.2.1 ag.2.2.2.1 0 (sourceCostLimit L i) cap pref
  have sb:=site_station_good n a fs sel ag all
  have mass:=source_layout_mass L
  rw [eq] at mass
  have bound:=Scan.capacity_totals (A:=A) vs va
  dsimp only at bound
  unfold AFShort.localWeight at mass
  have jcap:L.units[i].weight≤n := by
    have m : L.units[i].weight∈L.units.map LayerUnit.weight:=List.mem_map.mpr ⟨_,List.getElem_mem hi,rfl⟩
    have e:∀ xs:List Nat,∀ a∈xs,a≤xs.sum := by
      intro xs
      induction xs with
      | nil=>simp
      | cons x xs ih=>
        intro a am
        rcases List.mem_cons.mp am with rfl|am
        · simp
        · have h:=ih a am; simp;omega
    have q:=Nat.le_trans (e _ _ m) mass
    omega
  have r_eq:a.r=L.units[i].corridor.length:=by simp [a,sourceSite,source_unit_at L i hi]
  have j_eq:a.J=L.units[i].station.side.length:=by simp [a,sourceSite,source_unit_at L i hi]
  have rn:a.r≤n:=by rw [r_eq]; unfold LayerUnit.weight LayerUnit.rows at jcap; simp at jcap; omega
  have w_eq:L.units[i].weight=1+a.r+a.J := by rw [r_eq,j_eq];simp [LayerUnit.weight,LayerUnit.rows];omega
  let R:=sourceCostLimit L i
  have limit_up:sourceCostLimit L (i+1)=R+4000*(L.units[i].weight:Int) := by
    unfold R sourceCostLimit
    rw [prefix_weight_step L i hi,Int.natCast_add,Int.mul_add]
    omega
  have wlarge:0≤(a.J:Int) ∧ 0≤(a.r:Int):=by omega
  have mulJ:(n:Int)*a.J≤1000*a.J:=Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have mulR:(n:Int)*a.r≤1000*a.r:=Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have maxrange:maxst+4*(n:Int)*a.r≤sourceCostLimit L (i+1) := by
    unfold maxst
    rw [limit_up,w_eq,Int.natCast_add,Int.natCast_add]
    have rx:4*(n:Int)*a.r=4*((n:Int)*a.r):=Int.mul_assoc _ _ _
    rw [rx]
    change _+4+(n:Int)*a.J+2*n+4*((n:Int)*a.r)≤R+4000*(1+a.r+a.J)
    omega
  intro v vm
  change v∈siteAfter a fs sel at vm
  unfold siteAfter at vm
  by_cases z:a.r=0
  · rw [if_pos z] at vm
    have b:=sc v vm
    exact ⟨b.1,by omega⟩
  · rw [if_neg z] at vm
    have cl:∀ v∈st,0≤a.fee v ∧ a.fee v≤maxst+3*(n:Int)*a.r := by
      intro u um
      have h0:=sc u um
      have vld:=sb.2.1 u um
      have c:=sb.2.2.1 u um
      have f:=actual_chain_fee_bound n u ((sourceUnitAt L i).corridor.map Layer.realHole) vld c.1 c.2
        (by rw [List.length_map]; exact rn)
      change 0≤a.fee u ∧ a.fee u≤maxst+3*(n:Int)*a.r
      rw [List.length_map] at f
      change u.c≤a.fee u ∧ a.fee u≤u.c+3*(n:Int)*a.r at f
      omega
    have triangle:∀ y:Nat,y≤a.r→(y*(y+1)/2:Nat)≤(n:Int)*a.r := by
      intro y ym
      have e:=triangle_bound y n (by omega)
      have q:=Nat.mul_le_mul_right n ym
      have cc:triNat y≤a.r*n:=Nat.le_trans e q
      have z:(triNat y:Int)≤((a.r*n:Nat):Int):=Int.ofNat_le.mpr cc
      rw [Int.natCast_mul,Int.mul_comm] at z
      exact z
    have pc:∀ q,0≤q→q≤(a.r:Int)→0≤a.tri q ∧ a.tri q≤(n:Int)*a.r := by
      intro q l h
      exact tri_nat_int_bound n a.r q rn l h
    have cr:=corridor_after_cost_bound st a.r a.H a.endHoles a.endTasks n (a.P+a.J+3)
      a.fee a.tri sel sb.2 ag.2.2.1 ag.2.2.2.2.2.2 ag.2.2.2.2.2.1 0 (maxst+3*(n:Int)*a.r) ((n:Int)*a.r)
      cl triangle pc
    have q:=cr v vm
    have e:3*(n:Int)*a.r+(n:Int)*a.r=4*(n:Int)*a.r:=by simp [Int.mul_assoc];omega
    exact ⟨q.1,by omega⟩

#print axioms source_prefix_mass_eq
#print axioms ticket_prefix_mass_eq
#print axioms prefix_weight_step
#print axioms costlimit_word
#print axioms source_site_cost_bound

theorem true_initial_cost {T : RootedTree} {s : Nat} {A : Holes}
    (G : Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (sel : SelectorRule) :
    CostRange 0 (sourceCostLimit L 0)
      (initialAfter (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole)
       (sourceLeadHoles L) (sourceLeadTasks L) (trueLeadFee L) trueLeadTriangle sel) := by
  let n:=T.vertices.length
  let fs:=wholeFastLabels G s A
  let r:=L.leading.length
  have c0:=whole_fast_cost G vs ns va ha
  have b:=Nat.mul_le_mul nmax nmax
  have c:CostRange 0 40000000 fs := by intro v vm;have q:=c0 v vm;omega
  have hb:=source_lead_bounds vs va L eq
  have fc:=first_e_cap G vs va
  have ic:inputCap n n fs:=⟨fun v vm=>(fc v vm).1,fun v vm=>(fc v vm).2,fun v vm=>Or.inl (fc v vm).2.1⟩
  have sub:L.leading.Sublist (Scan.rows T s A) := by
    rw [←eq,AFSourceLayout.rows_eq]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  have rc: r≤n:=by
    have e:=sub.length_le
    simp [Scan.rows] at e
    exact Nat.le_trans e (depth_size vs)
  have e: (n:Int)*r≤1000000 := by
    have q:=Nat.mul_le_mul nmax (Nat.le_trans rc nmax)
    exact Int.ofNat_le.mpr q
  unfold initialAfter
  by_cases z:r=0
  · rw [if_pos z]
    intro v vm
    have q:=c v vm
    unfold sourceCostLimit
    have b:0≤(prefixWeight L 0:Int):=by omega
    omega
  · rw [if_neg z]
    have cl:∀ v∈fs,0≤trueLeadFee L v ∧ trueLeadFee L v≤40000000+3*(n:Int)*r := by
      intro v vm
      have q:=c v vm
      have cc:=fc v vm
      have f:=actual_chain_fee_bound n v (L.leading.map Layer.realHole) cc.1 cc.2.1 cc.2.2 (by simpa [r])
      rw [List.length_map] at f
      change v.c≤trueLeadFee L v ∧ trueLeadFee L v≤v.c+3*(n:Int)*r at f
      omega
    have triangle:∀ y:Nat,y≤r→(y*(y+1)/2:Nat)≤(n:Int)*r := by
      intro y ym
      have e:=triangle_bound y n (by omega)
      have q:=Nat.mul_le_mul_right n ym
      have cc:triNat y≤r*n:=Nat.le_trans e q
      have z:(triNat y:Int)≤((r*n:Nat):Int):=Int.ofNat_le.mpr cc
      rw [Int.natCast_mul,Int.mul_comm] at z
      exact z
    have pc:∀ q,0≤q→q≤(r:Int)→0≤trueLeadTriangle q ∧ trueLeadTriangle q≤(n:Int)*r :=
      fun q l h=>tri_nat_int_bound n r q rc l h
    have cr:=corridor_after_cost_bound fs r (L.leading.countP Layer.realHole) (sourceLeadHoles L)
      (sourceLeadTasks L) n n (trueLeadFee L) trueLeadTriangle sel ic hb.1 hb.2.2 hb.2.1
      0 (40000000+3*(n:Int)*r) ((n:Int)*r) cl triangle pc
    intro v vm
    have q:=cr v vm
    unfold sourceCostLimit
    have b:0≤(prefixWeight L 0:Int):=by omega
    have mul:3*(n:Int)*r=3*((n:Int)*r):=Int.mul_assoc _ _ _
    rw [mul] at q
    omega

#print axioms true_initial_cost

theorem layout_mass_1000 {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) : (L.units.map LayerUnit.weight).sum≤1000 := by
  have e:=source_layout_mass L
  rw [eq] at e
  unfold AFShort.localWeight at e
  have b:=Scan.capacity_totals (A:=A) vs va
  dsimp only at b
  omega

theorem stage_ticket_label_facts (n : Nat) (xs : List SchedUnit) (e : StageEvent) (t : Ticket)
    (cap:trimCap n e.kept) :
    ∀ v∈ticketInput n xs [e] t,Valid v.v ∧ key v.v=(t.2.1:Int) ∧ 2≤v.v.a ∧ v∈e.kept := by
  intro v vm
  obtain ⟨z,zm,eq,m,tf⟩:=(ticket_input_member n xs [e] t v).mp vm
  simp at zm
  subst z
  unfold ticketFilter at tf
  simp only [Bool.and_eq_true,decide_eq_true_eq] at tf
  have h:=tf.2
  unfold segmentEligible at h
  simp only [decide_eq_true_eq] at h
  exact ⟨(cap v m).1,tf.1.1,h.2.2.1,m⟩

theorem stage_emits_cost {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (e : StageEvent) (ec:trimCap T.vertices.length e.kept)
    (cost:CostRange 0 (sourceCostLimit L e.index) e.kept) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let es:=[e]
    let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
    ∀ w∈computedWrites n xs es geometry,0≤w.state.c ∧ w.state.c≤sourceCostLimit L w.dst := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let es:=[e]
  let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
  have mass:=layout_mass_1000 vs va nmax L eq
  change ∀ w∈computedWrites n xs es geometry,0≤w.state.c ∧ w.state.c≤sourceCostLimit L w.dst
  intro w wm
  obtain ⟨t,tm,m⟩:=List.mem_flatMap.mp wm
  have prop:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp tm
  obtain ⟨z,zm,start⟩:=active_has_event n xs es t prop.2.2
  simp [es] at zm
  subst z
  let sl:=layoutSlice L t
  let g:=geometry t
  let input:=ticketInput n xs es t
  let base:=ticketBase g.template input
  have h:=layout_slice_geom vs va nmax L eq t prop.1
  have ok:Rows.SliceOK sl:=h.1
  have light:=layout_slice_gap_bound n L t prop.1 prop.2.1
  have Rpos:0<sl.R:=by have p:=prop.2.1; change 0<t.2.2.2-t.2.2.1;omega
  have vc:=stage_ticket_label_facts n xs e t ec
  have word:∀ v∈input,Bridge.Word v.c := fun v m=>costlimit_word L mass e.index v.c (cost v (vc v m).2.2.2)
  have cols:=base_columns g.template input t.2.1 rfl (fun v m=>⟨(vc v m).2.1,word v m⟩)
  have facts:∀ j<base.m,2≤(base.f j).a ∧ 0≤(base.f j).c ∧ (base.f j).c≤sourceCostLimit L e.index := by
    intro j jm
    change j<(segmentColumns input).length at jm
    have v:=vc (segmentColumns input)[j] ((segment_columns_mem _ _).mp (List.getElem_mem jm))
    have c:=cost (segmentColumns input)[j] v.2.2.2
    simpa [base,ticketBase,List.getElem?_eq_getElem jm,bridgeOfLabel] using And.intro v.2.2.1 c

  have kcap:base.park.k≤1000 := by
    have av:activeTicket n xs es t=true:=prop.2.2
    unfold activeTicket at av
    cases z:input with
    | nil=>
      change ticketInput n xs es t=[] at z
      simp [z] at av
    | cons v vs=>
      have m:v∈input:=by simp [z]
      have q:=vc v m
      have b: key v.v≤(n:Int) := (ec v q.2.2.2).2.1
      change (t.2.1:Int)≤1000
      rw [←q.2.1]
      omega
  obtain ⟨rs,rm,wr⟩:=List.mem_flatMap.mp m
  let batch:=Rows.assemble base rs
  change rs∈Rows.calls (Rows.make sl) base at rm
  change w∈Bridge.writes batch at wr
  have arrays:Bridge.Arrays batch:=(Rows.slice_arrays ok cols rm).1
  have z:=Bridge.write_sound (Bridge.from_arrays arrays) wr
  have wf:=write_fee_prefix sl ok t Rpos light base rfl rs rm cols kcap
    (fun j jm=>(facts j jm).1)
    (fun i l h=>Int.le_trans (layout_slice_capacity vs va L eq t i).1 (by omega)) w wr
  have jcap:w.src.2<base.m:=z.2.1
  have wc:=facts w.src.2 jcap
  let ri:=(batch.ask w.src.1).i
  have wi:w.src.1<rs.length:=z.1
  have ri0:0<ri ∧ ri≤sl.R:=(row_request_bounds base ok Rpos rs rm w.src.1 wi).1 |> fun h=>⟨h,(row_request_bounds base ok Rpos rs rm w.src.1 wi).2.1⟩
  have dst:w.dst=t.2.2.1+ri:=z.2.2.1
  have capend:=ticket_first_bound n xs t prop.1
  rw [layout_schedule_length] at capend
  have ib:t.2.2.1+ri≤L.units.length:=by
    have e:sl.R=t.2.2.2-t.2.2.1:=rfl
    omega
  have massEq:=ticket_prefix_mass_eq L t ri ib
  change prefixWeight L (t.2.2.1+ri)=prefixWeight L t.2.2.1+slicePrefixMass sl ri at massEq
  have lim:sourceCostLimit L w.dst=sourceCostLimit L e.index+4000*(slicePrefixMass sl ri:Int) := by
    unfold sourceCostLimit
    rw [dst,massEq,Int.natCast_add,Int.mul_add,start]
    omega
  change (base.f w.src.2).c≤w.state.c ∧ w.state.c≤(base.f w.src.2).c+4000*(slicePrefixMass sl ri:Int) at wf
  rw [lim]
  omega

#print axioms layout_mass_1000
#print axioms stage_ticket_label_facts
#print axioms stage_emits_cost

def WritesCost (L : AFSourceLayout.Layout) (ws : List Bridge.Write) :=
  ∀ w∈ws,0≤w.state.c ∧ w.state.c≤sourceCostLimit L w.dst

theorem inbox_cost (L : AFSourceLayout.Layout) (ws : List Bridge.Write) (h:WritesCost L ws) (i : Nat) :
    CostRange 0 (sourceCostLimit L i) (readInbox ws i) := by
  intro v vm
  obtain ⟨w,wm,e,rfl⟩:=(inbox_members ws i v).mp vm
  simpa [decodeWrite,e] using h w wm

theorem kept_cost (n i : Nat) (xs : List SchedUnit) (wins : List Nat)
    (f q : List Label) (lo hi : Int) (fc:CostRange lo hi f) (qc:CostRange lo hi q) :
    CostRange lo hi (keptStage n xs wins i f q) := by
  intro v vm
  have m: v∈preStage n i f q:=(List.mem_filter.mp vm).1
  unfold preStage at m
  split at m
  · exact fc v m
  · have z:=compress_sound (List.mem_filter.mp m).1
    rcases List.mem_append.mp z with a|a
    · exact qc v a
    · exact fc v a

set_option maxHeartbeats 1500000 in
theorem causal_all_cost {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (sel : SelectorRule) (i fuel : Nat) (range:i+fuel≤L.units.length)
    (f : List Label) (fc:trimCap T.vertices.length f) (cost:CostRange 0 (sourceCostLimit L i) f)
    (ws : List Bridge.Write) (wc:writesCap T.vertices.length ws) (wcost:WritesCost L ws) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
    let as:=(List.range' i fuel).map (sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle)
    ∀ p∈runCausal n xs wins sel geometry i as f ws,
      CostRange 0 (sourceCostLimit L p.1.index) p.1.kept ∧ ∀ v∈p.1.kept,Bridge.Word v.c := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
  let site:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle
  change ∀ p∈runCausal n xs wins sel geometry i ((List.range' i fuel).map site) f ws,
    CostRange 0 (sourceCostLimit L p.1.index) p.1.kept ∧ ∀ v∈p.1.kept,Bridge.Word v.c
  have mass:=layout_mass_1000 vs va nmax L eq
  have len:wins.length=xs.length := by simp [wins,xs,layoutWins,window_length,layout_schedule_length]
  induction fuel generalizing i f ws with
  | zero=>simp [runCausal]
  | succ fuel ih=>
    have hi:i<L.units.length:=by omega
    have hidx:i<xs.length:=by rw [layout_schedule_length];exact hi
    let a:=site i
    let q:=readInbox ws i
    let ev:=stageRecord n xs wins sel i a f q
    let next:=computedWrites n xs [ev] geometry
    let rest:=runCausal n xs wins sel geometry (i+1) ((List.range' (i+1) fuel).map site) ev.out (ws++next)
    have qc:=read_inbox_cap n ws wc i
    have cq:=inbox_cost L ws wcost i
    have kv:trimCap n ev.kept := by
      intro v vm
      exact pre_stage_cap n i f q fc qc v (List.mem_filter.mp vm).1
    have kc:CostRange 0 (sourceCostLimit L i) ev.kept := kept_cost n i xs wins f q _ _ cost cq
    have kw:∀ v∈ev.kept,Bridge.Word v.c := fun v vm=>costlimit_word L mass i v.c (kc v vm)
    have p:=source_site_width n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i hi
    have ag:=source_site_good vs va L eq (trueStationPrefix L) (trueSiteFee L) trueTriangle i hi
    have kcap:=kept_stage_cap n xs wins i hidx len f q fc qc
    have kc0:inputCap n a.P ev.kept:=by rw [p];exact kcap
    have out:=actual_stage_ok n xs wins i hidx len f q fc qc a p ag sel
    have outCap:trimCap n ev.out:=out.2
    have outCost:CostRange 0 (sourceCostLimit L (i+1)) ev.out :=
      source_site_cost_bound vs va nmax L eq i hi _ sel kc0 kc
    have new:=all_writes_cap (wins:=wins) (geometry:=geometry) ev kv kw
      (fun t tm=>geometry_from_slice_good n wins t (layoutSlice L t) (layout_slice_geom vs va nmax L eq t tm))
      (fun t _ j _ _=>layout_slice_capacity vs va L eq t j)
      (fun t _ d hd=>geometry_from_slice_last t (layoutSlice L t) d hd)
    have newCost:WritesCost L next:=stage_emits_cost vs va nmax L eq ev kv kc
    have wcNext:writesCap n (ws++next) := by
      intro w wm;rcases List.mem_append.mp wm with a|b
      · exact wc w a
      · exact new.1 w b
    have costNext:WritesCost L (ws++next) := by
      intro w wm;rcases List.mem_append.mp wm with a|b
      · exact wcost w a
      · exact newCost w b
    intro p pm
    rw [List.range'_succ,List.map_cons] at pm
    change p∈(ev,q)::rest at pm
    rcases List.mem_cons.mp pm with rfl|m
    · exact ⟨kc,kw⟩
    · exact ih (i+1) (by omega) ev.out outCap outCost (ws++next) wcNext costNext p m

#print axioms inbox_cost
#print axioms kept_cost
#print axioms causal_all_cost

theorem true_source_all_word {T : RootedTree} {s : Nat} {A : Holes}
    (G : Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (sel : SelectorRule) (bound:selectorBound sel) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
    let f:=initialAfter (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole)
      (sourceLeadHoles L) (sourceLeadTasks L) (trueLeadFee L) trueLeadTriangle sel
    ∀ p∈runCausal n xs wins sel geometry 0 (trueSourceSites n L) f [],∀ v∈p.1.kept,Bridge.Word v.c := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
  let fs:=initialAfter (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole)
    (sourceLeadHoles L) (sourceLeadTasks L) (trueLeadFee L) trueLeadTriangle sel
  have hb:=source_lead_bounds vs va L eq
  have cap:trimCap n fs:=(initial_after_bounds G vs va n rfl L.leading.length (L.leading.countP Layer.realHole)
    (sourceLeadHoles L) (sourceLeadTasks L) hb.1 hb.2.1 hb.2.2 (trueLeadFee L) trueLeadTriangle sel bound).1
  have cost:=true_initial_cost G vs ns va ha nmax L eq sel
  have e:=causal_all_cost vs va nmax L eq sel 0 L.units.length (by omega) fs cap cost []
    (by simp [writesCap]) (by simp [WritesCost])
  change ∀ p∈runCausal n xs wins sel geometry 0 (trueSourceSites n L) fs [],∀ v∈p.1.kept,Bridge.Word v.c
  have id:(List.range' 0 L.units.length).map (sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle)
      = trueSourceSites n L := by simp [trueSourceSites,sourceSites,List.range_eq_range']
  rw [←id]
  exact fun p pm=>(e p pm).2

open P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

set_option maxHeartbeats 1800000 in
theorem full_charge_true_price (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (matrix : CurveRun→BatchGroup→Audit.Matrix) (priority : CurveRun→Round2.Priority) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let sel:=fullSelectorRule matrix priority
    let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
    let f:=initialAfter (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole)
          (sourceLeadHoles L) (sourceLeadTasks L) (trueLeadFee L) trueLeadTriangle sel
    let events:=(runCausal n xs wins sel geometry 0 (trueSourceSites n L) f []).map Prod.fst
    let cs:=geometryCalls n xs events geometry
    let input:=(events.map fun e=>e.kept.length).sum
    let rows:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)≤50000000*(n+3)*(n+3) :=
  full_charge_original_geometry G vs ns va ha nmax L eq (trueStationPrefix L) (trueSiteFee L) trueTriangle
    (trueLeadFee L) trueLeadTriangle matrix priority
    (true_source_all_word G vs ns va ha nmax L eq (fullSelectorRule matrix priority) (full_selector_bound matrix priority))

#print axioms true_source_all_word
#print axioms full_charge_true_price

end P2775Temporal.AFBridge