import AFParameterStart
namespace AFParameterCosts
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open AFZeroSmall (LayerUnit layerRows)
variable {T:RootedTree}
theorem param_site_cost {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=P2775Temporal.Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length)
    (i : Nat) (hi:i<L.units.length) (fs : List AFBridge.Label)
    (all:inputCap T.vertices.length
       (AFParameterGeometry.site T.vertices.length C L i).P fs)
    (cap:CostRange 0 (sourceCostLimit L i) fs) :
    CostRange 0 (sourceCostLimit L (i+1))
      (exactSiteAfter (AFParameterGeometry.site T.vertices.length C L i) fs) := by
  let n:=T.vertices.length
  let a:=AFParameterGeometry.site n C L i
  let st:=exactSiteStation a fs
  let maxst:=sourceCostLimit L i+4+(n:Int)*a.J+2*n
  have agc:a.good C:=AFParameterGeometry.site_good vs va L eq C i hi
  have ag:a.good n:=⟨agc.1,agc.2.1,agc.2.2.1,
    Nat.le_trans agc.2.2.2.1 hc,Nat.le_trans agc.2.2.2.2.1 hc,
    Nat.le_trans agc.2.2.2.2.2.1 hc,Nat.le_trans agc.2.2.2.2.2.2 hc⟩
  have pref:∀ m,0≤m→m≤(a.J:Int)→0≤a.pref m ∧ a.pref m≤(n:Int)*a.J := by
    intro m ml mh
    change m≤((sourceUnitAt L i).station.side.length:Int) at mh
    rw [source_unit_at L i hi] at mh
    have z:=station_prefix_range L eq i hi m ml mh
    change 0≤trueStationPrefix L i m ∧ trueStationPrefix L i m≤(n:Int)*(sourceUnitAt L i).station.side.length
    rw [source_unit_at L i hi]
    exact z

  have sc:CostRange 0 maxst st :=
    station_after_cost_bound fs a.h0 a.J a.midHoles a.midTasks n a.P a.pref (exactOrdinaryRule a.pref) all
      ⟨ag.1,ag.2.1⟩ ag.2.2.2.2.1 ag.2.2.2.1 0 (sourceCostLimit L i) cap pref
  have sb:=site_station_good n a fs (exactOrdinaryRule a.pref) ag all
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
  have r_eq:a.r=L.units[i].corridor.length:=by simp [a,AFParameterGeometry.site,sourceSite,source_unit_at L i hi]
  have j_eq:a.J=L.units[i].station.side.length:=by simp [a,AFParameterGeometry.site,sourceSite,source_unit_at L i hi]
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
  change v∈exactSiteAfter a fs at vm
  unfold exactSiteAfter at vm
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
      a.fee a.tri (exactOrdinaryRule a.tri) sb.2 ag.2.2.1 ag.2.2.2.2.2.2 ag.2.2.2.2.2.1 0 (maxst+3*(n:Int)*a.r) ((n:Int)*a.r)
      cl triangle pc
    have q:=cr v vm
    have e:3*(n:Int)*a.r+(n:Int)*a.r=4*(n:Int)*a.r:=by simp [Int.mul_assoc];omega
    exact ⟨q.1,by omega⟩




theorem param_initial_cost {T : RootedTree} {s : Nat} {A : Holes}
    (G : Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length) (sel : SelectorRule) :
    CostRange 0 (sourceCostLimit L 0)
      (initialAfter (AFParameterStart.entries G s A C) L.leading.length (L.leading.countP Layer.realHole)
       (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) (trueLeadFee L) trueLeadTriangle sel) := by
  let n:=T.vertices.length
  let fs:=AFParameterStart.entries G s A C
  let r:=L.leading.length
  have c0:=whole_fast_cost G vs ns va ha
  have b:=Nat.mul_le_mul nmax nmax
  have c:CostRange 0 40000000 fs := by intro v vm;have q:=c0 v (AFParameterStart.entries_sub G s A C v vm).1;omega
  have hb:=source_lead_bounds vs va L eq
  have fc:trimCap n fs:=by
    intro v vm
    have q:=(AFParameterStart.entries_sub G s A C v vm).2
    exact ⟨q.1,by omega,by omega⟩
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
    have cr:=corridor_after_cost_bound fs r (L.leading.countP Layer.realHole) (min C (sourceLeadHoles L))
      (min C (sourceLeadTasks L)) n n (trueLeadFee L) trueLeadTriangle sel ic hb.1 (Nat.le_trans (Nat.min_le_left _ _) hc) (Nat.le_trans (Nat.min_le_left _ _) hc)
      0 (40000000+3*(n:Int)*r) ((n:Int)*r) cl triangle pc
    intro v vm
    have q:=cr v vm
    unfold sourceCostLimit
    have b:0≤(prefixWeight L 0:Int):=by omega
    have mul:3*(n:Int)*r=3*((n:Int)*r):=Int.mul_assoc _ _ _
    rw [mul] at q
    omega



theorem param_emits_cost {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length)
    (e : StageEvent) (ec:trimCap C e.kept)
    (cost:CostRange 0 (sourceCostLimit L e.index) e.kept) :
    let n:=C
    let xs:=layoutSchedule T.vertices.length L
    let es:=[e]
    let geometry:=fun t=>AFParameterGeometry.geometry C L t
    ∀ w∈computedWrites n xs es geometry,0≤w.state.c ∧ w.state.c≤sourceCostLimit L w.dst := by
  let n:=C
  let xs:=layoutSchedule T.vertices.length L
  let es:=[e]
  let geometry:=fun t=>AFParameterGeometry.geometry C L t
  have mass:=layout_mass_1000 vs va nmax L eq
  change ∀ w∈computedWrites n xs es geometry,0≤w.state.c ∧ w.state.c≤sourceCostLimit L w.dst
  intro w wm
  obtain ⟨t,tm,m⟩:=List.mem_flatMap.mp wm
  have prop:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp tm
  obtain ⟨z,zm,start⟩:=active_has_event n xs es t prop.2.2
  simp [es] at zm
  subst z
  let sl:=AFParameterGeometry.clipSlice C (layoutSlice L t)
  let g:=geometry t
  let input:=ticketInput n xs es t
  let base:=ticketBase g.template input
  have h:=AFParameterGeometry.geometry_good vs va nmax L eq C t prop.1
  have ok:Rows.SliceOK sl:=h.1
  have light:=AFParameterGeometry.gap_bound T.vertices.length C hc L t prop.1 prop.2.1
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
    (fun i l h=>Int.le_trans (AFParameterGeometry.geometry_capacity C L t i).1 (by omega)) w wr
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
  have side_eq (i:Nat):Rows.sideCount sl i=Rows.sideCount (layoutSlice L t) i:=by induction i <;> simp_all [Rows.sideCount,sl,AFParameterGeometry.clipSlice]
  have massClip:slicePrefixMass sl ri=slicePrefixMass (layoutSlice L t) ri:=by
    unfold slicePrefixMass
    rw [side_eq]
    rfl
  rw [←massClip] at massEq
  have lim:sourceCostLimit L w.dst=sourceCostLimit L e.index+4000*(slicePrefixMass sl ri:Int) := by
    unfold sourceCostLimit
    rw [dst,massEq,Int.natCast_add,Int.mul_add,start]
    omega
  change (base.f w.src.2).c≤w.state.c ∧ w.state.c≤(base.f w.src.2).c+4000*(slicePrefixMass sl ri:Int) at wf
  rw [lim]
  omega



#print axioms param_site_cost
#print axioms param_initial_cost
#print axioms param_emits_cost
end AFParameterCosts

