import AFSelectorRect
namespace P2775Temporal.AFBridge

def ordinaryBatchCalls (pref:Int→Int) (mode:BatchMode) (holes tasks B:Nat) (fs:List CurveRecord) : List SelectCharge :=
  (actualRuns fs).map fun r=>
    let g:=makeBatchGroup mode holes tasks B r
    ⟨groupWidth g,r.items.length,ordinaryProbes pref r g⟩

theorem ordinary_batch_rows (pref:Int→Int) (mode:BatchMode) (holes tasks B:Nat) (fs:List CurveRecord) :
    ((ordinaryBatchCalls pref mode holes tasks B fs).map SelectCharge.rows).sum=
      denseSum (actualBatchGroups mode holes tasks B fs) := by
  unfold ordinaryBatchCalls denseSum actualBatchGroups
  simp only [List.map_map]
  rfl

theorem ordinary_batch_cols (pref:Int→Int) (mode:BatchMode) (holes tasks B:Nat) (fs:List CurveRecord) :
    ((ordinaryBatchCalls pref mode holes tasks B fs).map SelectCharge.cols).sum=fs.length := by
  unfold ordinaryBatchCalls
  rw [List.map_map]
  change ((actualRuns fs).map (fun r=>r.items.length)).sum=fs.length
  rw [←List.length_flatMap,(actual_runs_exact fs).covers]
  exact radix_lex_length CurveRecord.code CurveRecord.shift fs

theorem ordinary_batch_probe_ok (pref:Int→Int) (mode:BatchMode) (holes tasks B:Nat) (fs:List CurveRecord)
    (mon:∀ r∈actualRuns fs,let g:=makeBatchGroup mode holes tasks B r
      Audit.Monge (Round2.view (ordinaryMatrix pref r g) (groupWidth g) r.items.length)) :
    ∀ c∈ordinaryBatchCalls pref mode holes tasks B fs,c.ok := by
  intro c cm
  obtain ⟨r,rm,rfl⟩:=List.mem_map.mp cm
  exact ordinary_probe_bound pref r _ (mon r rm)

theorem sum_nat_append17 (a b:List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.add_assoc]

def ordinarySiteCalls (a:SiteArgs) (fs:List Label) :=
  ordinaryBatchCalls a.pref .debt a.midHoles a.midTasks a.J (siteDebt a fs)++
  ordinaryBatchCalls a.pref .extra a.midHoles a.midTasks a.J (siteExtra a fs)++
  ordinaryBatchCalls a.tri .release a.endHoles a.endTasks a.r (siteRelease a fs (exactOrdinaryRule a.pref))

theorem ordinary_site_call_rows (a:SiteArgs) (fs:List Label) :
    ((ordinarySiteCalls a fs).map SelectCharge.rows).sum=(exactSiteGroups a fs).rowBill := by
  unfold ordinarySiteCalls exactSiteGroups siteGroups OrdinaryGroups.rowBill
  simp only [List.map_append,sum_nat_append17,ordinary_batch_rows]

theorem ordinary_site_call_cols (a:SiteArgs) (fs:List Label) :
    ((ordinarySiteCalls a fs).map SelectCharge.cols).sum≤50*fs.length+4*(exactSiteGroups a fs).rowBill := by
  unfold ordinarySiteCalls
  simp only [List.map_append,sum_nat_append17,ordinary_batch_cols]
  have st:=station_curve_count fs a.h0 a.J a.midHoles a.midTasks
  change (siteDebt a fs).length+(siteExtra a fs).length≤10*fs.length at st
  have chain:=exact_site_chain_bound a fs
  have rl:(siteRelease a fs (exactOrdinaryRule a.pref)).length≤(exactSiteStation a fs).length := by
    unfold siteRelease
    split
    · simp
    · exact release_curve_count _ _ _ _ _ _
  omega

open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan

theorem source_site_calls_ok {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ncap:T.vertices.length≤1000)
    (i:Nat) (hi:i<L.units.length) (fs:List Label) :
    let a:=sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
    ∀ c∈ordinarySiteCalls a fs,c.ok := by
  let a:=sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
  have j:a.J=L.units[i].station.side.length:=by simp [a,sourceSite,source_unit_at L i hi]
  have p:a.pref=trueStationPrefix L i:=rfl
  have r:a.r=L.units[i].corridor.length:=by simp [a,sourceSite,source_unit_at L i hi]
  have q:a.tri=trueTriangle i:=rfl
  have rs:a.r≤1000 := by
    have m:=source_layout_mass L
    rw [eq] at m
    have mm:L.units[i].weight∈L.units.map AFZeroSmall.LayerUnit.weight:=List.mem_map.mpr ⟨_,List.getElem_mem hi,rfl⟩
    have e:∀ xs:List Nat,∀ a∈xs,a≤xs.sum := by
      intro xs
      induction xs with
      | nil=>simp
      | cons x xs ih=>
        intro a am
        rcases List.mem_cons.mp am with rfl|am
        · simp
        · have h:=ih a am;simp;omega
    have bound:=e _ _ mm
    unfold AFShort.localWeight at m
    have w:L.units[i].corridor.length≤L.units[i].weight := by
      unfold AFZeroSmall.LayerUnit.weight AFZeroSmall.LayerUnit.rows
      simp;omega
    have cap:=Scan.capacity_totals (A:=A) vs va
    dsimp only at cap
    rw [r]
    omega
  change ∀ c∈ordinarySiteCalls a fs,c.ok
  unfold ordinarySiteCalls
  intro c cm
  rw [List.mem_append,List.mem_append] at cm
  rcases cm with (cm|cm)|cm
  · refine ordinary_batch_probe_ok _ _ _ _ _ _ ?_ c cm
    intro rr rm
    unfold siteDebt at rm
    rw [j] at rm
    rw [p,j]
    exact actual_station_debt_rect L eq ncap i hi fs a.h0 a.midHoles a.midTasks rr rm
  · refine ordinary_batch_probe_ok _ _ _ _ _ _ ?_ c cm
    intro rr rm
    unfold siteExtra at rm
    rw [j] at rm
    rw [p,j]
    exact actual_station_extra_rect L eq ncap i hi fs a.h0 a.midHoles a.midTasks rr rm
  · refine ordinary_batch_probe_ok _ _ _ _ _ _ ?_ c cm
    intro rr rm
    rw [q]
    unfold siteRelease at rm
    split at rm
    · simp [actualRuns,sortedCurves,radixLex,groupRuns] at rm
    · exact actual_release_rect _ a.r a.H a.endHoles a.endTasks a.fee i rs rr rm

#print axioms ordinary_batch_rows
#print axioms ordinary_batch_cols
#print axioms ordinary_batch_probe_ok
#print axioms ordinary_site_call_rows
#print axioms ordinary_site_call_cols
#print axioms source_site_calls_ok


theorem exact_event_site (n:Nat) (xs:List SchedUnit) (wins:List Nat)
    (geom:Ticket→TicketGeometry) (i:Nat) (as:List SiteArgs) (f:List Label) (ws:List Bridge.Write)
    (e:StageEvent) (em:e∈causalEvents n xs wins geom i as f ws) :
    ∃ a,as[e.index-i]?=some a ∧ e.groups=exactSiteGroups a e.kept := by
  induction as generalizing i f ws with
  | nil=>simp [causalEvents,runCausalExact] at em
  | cons a as ih=>
    let q:=readInbox ws i
    let h:=exactStageRecord n xs wins i a f q
    let tail:=causalEvents n xs wins geom (i+1) as h.out (ws++computedWrites n xs [h] geom)
    change e∈h::tail at em
    rcases List.mem_cons.mp em with eq|m
    · subst e
      refine ⟨a,?_,rfl⟩
      change (a::as)[i-i]?=some a
      simp
    · obtain ⟨b,r,z⟩:=ih (i+1) h.out (ws++computedWrites n xs [h] geom) m
      have q:=exact_event_index_range n xs wins geom (i+1) as h.out (ws++computedWrites n xs [h] geom) e m
      refine ⟨b,?_,z⟩
      rw [show e.index-i=e.index-(i+1)+1 by omega]
      simpa using r

theorem exact_source_event_site {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes)
    (L:AFSourceLayout.Layout) (e:StageEvent) (em:e∈exactSourceEvents G s A L) :
    e.index<L.units.length ∧ e.groups=exactSiteGroups
      (sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index) e.kept := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let as:=trueSourceSites n L
  let f:=exactSourceInit G s A L
  have ix:=exact_event_index_range n xs wins geom 0 as f [] e em
  have al:as.length=L.units.length:=by simp [as,trueSourceSites,sourceSites]
  have lt:e.index<L.units.length:=by omega
  obtain ⟨a,mem,g⟩:=exact_event_site n xs wins geom 0 as f [] e em
  change (trueSourceSites n L)[e.index-0]?=some a at mem
  simp [trueSourceSites,sourceSites,List.getElem?_map,List.getElem?_range lt] at mem
  exact ⟨lt,by rw [g,←mem]⟩

def sourceOrdinarySiteCalls {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes)
    (L:AFSourceLayout.Layout) :=
  (exactSourceEvents G s A L).flatMap fun e=>ordinarySiteCalls
      (sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index) e.kept

theorem sum_flat_map_nat (xs:List α) (f:α→List β) (g:β→Nat) :
    ((xs.flatMap f).map g).sum=(xs.map fun x=>((f x).map g).sum).sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [List.flatMap_cons,sum_nat_append17,ih]

theorem source_site_calls_rows {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes)
    (L:AFSourceLayout.Layout) :
    ((sourceOrdinarySiteCalls G s A L).map SelectCharge.rows).sum=
      ((exactSourceEvents G s A L).map fun e=>e.groups.rowBill).sum := by
  unfold sourceOrdinarySiteCalls
  rw [sum_flat_map_nat]
  congr 1
  apply List.map_congr_left
  intro e em
  rw [ordinary_site_call_rows,←(exact_source_event_site G s A L e em).2]

theorem source_site_calls_cols {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes)
    (L:AFSourceLayout.Layout) :
    ((sourceOrdinarySiteCalls G s A L).map SelectCharge.cols).sum≤
      50*((exactSourceEvents G s A L).map fun e=>e.kept.length).sum+
      4*((exactSourceEvents G s A L).map fun e=>e.groups.rowBill).sum := by
  unfold sourceOrdinarySiteCalls
  rw [sum_flat_map_nat]
  have q:=map_sum_mono (exactSourceEvents G s A L)
    (fun e=>((ordinarySiteCalls (sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index) e.kept).map SelectCharge.cols).sum)
    (fun e=>50*e.kept.length+4*e.groups.rowBill)
    (fun e em=>by dsimp only;rw [(exact_source_event_site G s A L e em).2];exact ordinary_site_call_cols _ _)
  rw [map_sum_add,map_sum_mul,map_sum_mul] at q
  exact q

theorem source_site_calls_all_ok {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ncap:T.vertices.length≤1000) :
    ∀ c∈sourceOrdinarySiteCalls G s A L,c.ok := by
  intro c cm
  obtain ⟨e,em,cc⟩:=List.mem_flatMap.mp cm
  exact source_site_calls_ok vs va L eq ncap e.index (exact_source_event_site G s A L e em).1 e.kept c cc

theorem source_site_probes {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ncap:T.vertices.length≤1000) :
    let es:=exactSourceEvents G s A L
    let rows:=(es.map fun e=>e.groups.rowBill).sum
    let input:=(es.map fun e=>e.kept.length).sum
    ((sourceOrdinarySiteCalls G s A L).map SelectCharge.probes).sum≤37*rows+25*(50*input+4*rows) := by
  have q:=combined_select_charge (sourceOrdinarySiteCalls G s A L) (source_site_calls_all_ok G vs va L eq ncap)
  rw [source_site_calls_rows] at q
  have p:=source_site_calls_cols G s A L
  have z:=Nat.mul_le_mul_left 25 p
  dsimp only
  omega

#print axioms exact_event_site
#print axioms exact_source_event_site
#print axioms source_site_calls_rows
#print axioms source_site_calls_cols
#print axioms source_site_calls_all_ok
#print axioms source_site_probes


def sourceLeadCalls {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes)
    (L:AFSourceLayout.Layout) :=
  if L.leading.length=0 then [] else ordinaryBatchCalls trueLeadTriangle .release
    (sourceLeadHoles L) (sourceLeadTasks L) L.leading.length
    (releaseCurves (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole)
      (sourceLeadHoles L) (sourceLeadTasks L) (trueLeadFee L))

theorem source_lead_calls_spec {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ncap:T.vertices.length≤1000) :
    let n:=T.vertices.length
    let cs:=sourceLeadCalls G s A L
    (cs.map SelectCharge.rows).sum≤9*(n+1)*(n+1) ∧
    (cs.map SelectCharge.cols).sum≤(wholeFastLabels G s A).length ∧ ∀ c∈cs,c.ok := by
  let n:=T.vertices.length
  let fs:=wholeFastLabels G s A
  let r:=L.leading.length
  let H:=L.leading.countP Layer.realHole
  let holes:=sourceLeadHoles L
  let tasks:=sourceLeadTasks L
  let curves:=releaseCurves fs r H holes tasks (trueLeadFee L)
  have hb:=source_lead_bounds vs va L eq
  have fc:=first_e_cap G vs va
  have inp:inputCap n n fs:=⟨fun v m=>(fc v m).1,fun v m=>(fc v m).2,fun v m=>Or.inl (fc v m).2.1⟩
  have sub:L.leading.Sublist (Scan.rows T s A) := by
    rw [←eq,AFSourceLayout.rows_eq]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  have rc:r≤n:=by
    have e:=sub.length_le
    simp [Scan.rows] at e
    exact Nat.le_trans e (depth_size vs)
  have rmax:r≤1000:=by omega
  change ((sourceLeadCalls G s A L).map SelectCharge.rows).sum≤_ ∧
    ((sourceLeadCalls G s A L).map SelectCharge.cols).sum≤_ ∧ _
  unfold sourceLeadCalls
  by_cases z:r=0
  · rw [if_pos z]
    simp
  · rw [if_neg z]
    change ((ordinaryBatchCalls trueLeadTriangle .release holes tasks r curves).map SelectCharge.rows).sum≤_ ∧
      ((ordinaryBatchCalls trueLeadTriangle .release holes tasks r curves).map SelectCharge.cols).sum≤fs.length ∧ _
    have e:=release_curves_facts fs r H holes tasks n n (trueLeadFee L) inp hb.1 hb.2.1 hb.2.2
    have c:curveCap n curves:=fun x m=>⟨(e x m).1,(e x m).2.1⟩
    have group:=actual_group_spec n _ c .release holes tasks r
    have row:=initial_group_rows n _ group (fun g m=>by
      obtain ⟨rr,rm,rfl⟩:=List.mem_map.mp m
      simp [makeBatchGroup]
      omega)
    rw [ordinary_batch_rows,ordinary_batch_cols]
    refine ⟨row,release_curve_count _ _ _ _ _ _,?_⟩
    apply ordinary_batch_probe_ok
    intro rr rm
    exact actual_release_rect fs r H holes tasks (trueLeadFee L) 0 rmax rr rm

theorem source_ordinary_calls_covered {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ncap:T.vertices.length≤1000) :
    let n:=T.vertices.length
    let es:=exactSourceEvents G s A L
    let rows:=(es.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let input:=(es.map fun e=>e.kept.length).sum
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    let cs:=sourceLeadCalls G s A L++sourceOrdinarySiteCalls G s A L
    (cs.map SelectCharge.rows).sum≤ord.rows ∧
    (cs.map SelectCharge.cols).sum≤ord.curveColumns ∧
    (cs.map SelectCharge.probes).sum≤ord.probes := by
  let n:=T.vertices.length
  let es:=exactSourceEvents G s A L
  let rows:=(es.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
  let input:=(es.map fun e=>e.kept.length).sum
  let init:=(wholeFastLabels G s A).length
  let ord:=makeOrdinaryLedger n input rows init
  let cs:=sourceLeadCalls G s A L++sourceOrdinarySiteCalls G s A L
  have h:=source_lead_calls_spec G vs va L eq ncap
  have r:=source_site_calls_rows G s A L
  have c:=source_site_calls_cols G s A L
  change ((sourceLeadCalls G s A L).map SelectCharge.rows).sum≤9*(n+1)*(n+1) ∧ _ at h
  change ((sourceOrdinarySiteCalls G s A L).map SelectCharge.rows).sum=(es.map fun e=>e.groups.rowBill).sum at r
  change ((sourceOrdinarySiteCalls G s A L).map SelectCharge.cols).sum≤50*input+4*(es.map fun e=>e.groups.rowBill).sum at c
  have rb:(cs.map SelectCharge.rows).sum≤ord.rows := by
    unfold cs
    rw [List.map_append,sum_nat_append17,r]
    change _≤rows
    unfold rows
    exact Nat.le_trans (Nat.add_le_add_right h.1 _) (by omega)
  have cb:(cs.map SelectCharge.cols).sum≤ord.curveColumns := by
    unfold cs
    rw [List.map_append,sum_nat_append17]
    change _≤10*input+(40*input+4*rows+init)
    unfold rows init
    omega
  have ok:∀ c∈cs,c.ok := by
    intro c cm
    rcases List.mem_append.mp cm with cm|cm
    · exact h.2.2 c cm
    · exact source_site_calls_all_ok G vs va L eq ncap c cm
  have pr:=combined_select_charge cs ok
  have ra:=Nat.mul_le_mul_left 37 rb
  have ca:=Nat.mul_le_mul_left 25 cb
  change (cs.map SelectCharge.rows).sum≤ord.rows ∧ (cs.map SelectCharge.cols).sum≤ord.curveColumns ∧ (cs.map SelectCharge.probes).sum≤ord.probes
  exact ⟨rb,cb,by change (cs.map SelectCharge.probes).sum≤37*ord.rows+25*ord.curveColumns;omega⟩

#print axioms source_lead_calls_spec
#print axioms source_ordinary_calls_covered

end P2775Temporal.AFBridge