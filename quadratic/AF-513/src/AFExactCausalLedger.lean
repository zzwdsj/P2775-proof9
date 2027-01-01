import AFExactOrdinary
namespace P2775Temporal.AFBridge

def causalEvents (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (geometry : Ticket→TicketGeometry) (i : Nat) (as : List SiteArgs)
    (f : List Label) (ws : List Bridge.Write) :=
  (runCausalExact n xs wins geometry i as f ws).map Prod.fst

theorem exact_event_fields (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (geom : Ticket→TicketGeometry) (i : Nat) (as : List SiteArgs)
    (f : List Label) (ws : List Bridge.Write) :
    let es:=causalEvents n xs wins geom i as f ws
    es.map StageEvent.index=List.range' i as.length ∧
    es.map (fun e=>e.groups.P)=as.map SiteArgs.P ∧
    es.map (fun e=>e.groups.J+e.groups.r)=as.map (fun a=>a.J+a.r) := by
  induction as generalizing i f ws with
  | nil=>simp [causalEvents,runCausalExact]
  | cons a as ih=>
    let q:=readInbox ws i
    let e:=exactStageRecord n xs wins i a f q
    let rest:=causalEvents n xs wins geom (i+1) as e.out (ws++computedWrites n xs [e] geom)
    have h:=ih (i+1) e.out (ws++computedWrites n xs [e] geom)
    change (e::rest).map StageEvent.index=_ ∧
      (e::rest).map (fun e=>e.groups.P)=_ ∧
      (e::rest).map (fun e=>e.groups.J+e.groups.r)=_
    change rest.map StageEvent.index=_ ∧ _ ∧ _ at h
    simp only [List.map_cons,List.length_cons,List.range'_succ]
    change (i::rest.map StageEvent.index)=i::List.range' (i+1) as.length ∧
      (a.P::rest.map (fun e=>e.groups.P))=a.P::as.map SiteArgs.P ∧
      ((a.J+a.r)::rest.map (fun e=>e.groups.J+e.groups.r))=(a.J+a.r)::(as.map fun a=>a.J+a.r)
    exact ⟨congrArg (List.cons i) h.1,congrArg (List.cons a.P) h.2.1,congrArg (List.cons (a.J+a.r)) h.2.2⟩

theorem exact_event_length (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (geom : Ticket→TicketGeometry) (i : Nat) (as : List SiteArgs)
    (f : List Label) (ws : List Bridge.Write) :
    (causalEvents n xs wins geom i as f ws).length=as.length := by
  have e:=(exact_event_fields n xs wins geom i as f ws).1
  have h:=congrArg List.length e
  simpa using h

theorem site_plan_fields (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (len:wins.length=xs.length) (i : Nat) (as : List SiteArgs) (h:SitePlan n xs wins len i as) :
    (as≠[]→i+as.length≤xs.length) ∧
    as.map SiteArgs.P=((siteWidths n xs wins).drop i).take as.length ∧
    (as.map fun a=>a.J+a.r).sum≤(((xs.drop i).take as.length).map SchedUnit.w).sum := by
  induction h with
  | nil i=>simp
  | @cons i a as hi P good w tail ih=>
    refine ⟨?_,?_,?_⟩
    · intro _
      by_cases z:as=[]
      · simp [z];omega
      · have e:=ih.1 z
        simp;omega
    · simp only [List.map_cons,List.length_cons]
      rw [List.drop_eq_getElem_cons (by simp [siteWidths,List.length_zipWith,len];exact hi),
        List.take_succ_cons,←ih.2.1,←P]
    · simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [List.drop_eq_getElem_cons hi,List.take_succ_cons,List.map_cons,List.sum_cons]
      omega


theorem exact_event_index_range (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (geom : Ticket→TicketGeometry) (i : Nat) (as : List SiteArgs)
    (f : List Label) (ws : List Bridge.Write) (e : StageEvent)
    (em:e∈causalEvents n xs wins geom i as f ws) :
    i≤e.index ∧ e.index<i+as.length := by
  have m:e.index∈(causalEvents n xs wins geom i as f ws).map StageEvent.index:=List.mem_map.mpr ⟨e,em,rfl⟩
  rw [(exact_event_fields n xs wins geom i as f ws).1] at m
  obtain ⟨j,jm,eq⟩:=List.mem_range'.mp m
  simp at eq
  omega

theorem exact_zero_kept (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (geom : Ticket→TicketGeometry) (as : List SiteArgs) (f : List Label) (ws : List Bridge.Write)
    (fc:trimCap n f) (e : StageEvent) (em:e∈causalEvents n xs wins geom 0 as f ws)
    (zero:e.index=0) : e.kept.length≤f.length ∧ trimCap n e.kept := by
  cases as with
  | nil=>simp [causalEvents,runCausalExact] at em
  | cons a as=>
    let q:=readInbox ws 0
    let h:=exactStageRecord n xs wins 0 a f q
    let rest:=causalEvents n xs wins geom 1 as h.out (ws++computedWrites n xs [h] geom)
    change e∈h::rest at em
    rcases List.mem_cons.mp em with eq|m
    · subst e
      refine ⟨initial_keep_count n xs wins f q,?_⟩
      intro v vm
      have m: v∈f:=(List.mem_filter.mp vm).1
      exact fc v m
    · have r:=exact_event_index_range n xs wins geom 1 as h.out (ws++computedWrites n xs [h] geom) e m
      omega

theorem exact_positive_bands (n : Nat) (es : List StageEvent)
    (h:∀ e∈es,statesBound n e.groups.P e.kept) :
    BandSchedule n (es.map fun e=>e.groups.P) (es.map StageEvent.kept) := by
  induction es with
  | nil=>exact BandSchedule.nil
  | cons x xs ih=>
    exact BandSchedule.cons (h x (by simp)) (ih (fun e m=>h e (by simp [m])))

#print axioms exact_event_fields
#print axioms exact_event_length
#print axioms site_plan_fields
#print axioms exact_event_index_range
#print axioms exact_zero_kept
#print axioms exact_positive_bands


theorem exact_rows_bound (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (len:wins.length=xs.length) (geom : Ticket→TicketGeometry) (as : List SiteArgs)
    (plan:SitePlan n xs wins len 0 as) (f : List Label) (ws : List Bridge.Write)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen:xs.length≤n) (win:wins.sum≤6*n)
    (h:∀ e∈causalEvents n xs wins geom 0 as f ws,e.groups.ok n) :
    ((causalEvents n xs wins geom 0 as f ws).map fun e=>e.groups.rowBill).sum≤31941*n*(n+1) := by
  let es:=causalEvents n xs wins geom 0 as f ws
  let gs:=es.map StageEvent.groups
  have ef:=exact_event_fields n xs wins geom 0 as f ws
  have el:=exact_event_length n xs wins geom 0 as f ws
  have pf:=site_plan_fields n xs wins len 0 as plan
  have pl:as.length≤xs.length := by by_cases z:as=[];simp [z];have h:=pf.1 z;omega
  have ww:=width_sum n xs wins mass th len ulen win
  have w1:(as.map SiteArgs.P).sum≤(siteWidths n xs wins).sum := by
    rw [pf.2.1]
    exact sublist_nat_sum ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have w2:=sublist_nat_sum (((List.take_sublist as.length (xs.drop 0)).trans (List.drop_sublist 0 xs)).map SchedUnit.w)
  have a:∀ g∈gs,g.ok n := by intro g gm;obtain ⟨e,em,rfl⟩:=List.mem_map.mp gm;exact h e em
  have B:=ordinary_rows_total n gs a
    (by unfold gs;rw [List.map_map];change (es.map (fun e=>e.groups.P)).sum≤_;rw [ef.2.1];omega)
    (by unfold gs;rw [List.map_map];change (es.map (fun e=>e.groups.J+e.groups.r)).sum≤_;rw [ef.2.2];have z:=pf.2.2;omega)
    (by unfold gs;rw [List.length_map,el];omega)
  unfold gs at B
  rw [List.map_map] at B
  exact B

theorem exact_kept_bound (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (len:wins.length=xs.length) (geom : Ticket→TicketGeometry) (as : List SiteArgs)
    (plan:SitePlan n xs wins len 0 as) (f : List Label) (ws : List Bridge.Write)
    (fc:trimCap n f)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen:xs.length≤n) (win:wins.sum≤6*n)
    (valid:∀ e∈causalEvents n xs wins geom 0 as f ws,0<e.index→statesBound n e.groups.P e.kept) :
    ((causalEvents n xs wins geom 0 as f ws).map fun e=>e.kept.length).sum≤15912*n*(n+1)+f.length := by
  let es:=causalEvents n xs wins geom 0 as f ws
  have ef:=exact_event_fields n xs wins geom 0 as f ws
  have el:=exact_event_length n xs wins geom 0 as f ws
  have pf:=site_plan_fields n xs wins len 0 as plan
  have pl:as.length≤xs.length := by by_cases z:as=[];simp [z];have h:=pf.1 z;omega
  have ww:=width_sum n xs wins mass th len ulen win
  have w1:(as.map SiteArgs.P).sum≤(siteWidths n xs wins).sum := by
    rw [pf.2.1]
    exact sublist_nat_sum ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  change (es.map fun e=>e.kept.length).sum≤_
  cases ez:es with
  | nil=>simp
  | cons e tail=>
    have ll:as.length=tail.length+1 := by rw [←el]; change es.length=_; rw [ez];simp
    have idx:=ef.1
    change es.map StageEvent.index=_ at idx
    rw [ez,ll,List.range'_succ,List.map_cons] at idx
    have same:=List.cons.inj idx
    have h0:e.kept.length≤f.length := (exact_zero_kept n xs wins geom as f ws fc e (by change e∈es;rw [ez];simp) same.1).1
    have htail:∀ t∈tail,statesBound n t.groups.P t.kept := by
      intro t tm
      have m:t.index∈tail.map StageEvent.index:=List.mem_map.mpr ⟨t,tm,rfl⟩
      rw [same.2] at m
      obtain ⟨j,jm,je⟩:=List.mem_range'.mp m
      simp at je
      exact valid t (by change t∈es;rw [ez];simp [tm]) (by omega)
    have b:=ordinary_band_sum n _ _ (exact_positive_bands n tail htail)
    rw [List.map_map] at b
    change (tail.map fun e=>e.kept.length).sum≤_ at b
    have width:=ef.2.1
    change (es.map fun e=>e.groups.P)=_ at width
    rw [ez,List.map_cons] at width
    have total: (tail.map fun e=>e.groups.P).sum+tail.length≤884*n := by
      have w:=congrArg List.sum width
      simp only [List.sum_cons] at w
      omega
    have q:=Nat.mul_le_mul_left (18*(n+1)) total
    rw [List.length_map] at b
    have r: (18*(n+1))*(884*n)=15912*n*(n+1) := by
      calc
        _=(18*884)*(n*(n+1)):=by ac_rfl
        _=_:=by simp [Nat.mul_assoc]
    rw [r] at q
    simp only [List.map_cons,List.sum_cons]
    omega

#print axioms exact_rows_bound
#print axioms exact_kept_bound


open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan
open P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

def exactSourceInit (G : Scan.Adj T) (s : Nat) (A : Holes) (L : AFSourceLayout.Layout) :=
  initialAfter (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole)
    (sourceLeadHoles L) (sourceLeadTasks L) (trueLeadFee L) trueLeadTriangle (exactOrdinaryRule trueLeadTriangle)

def exactSourceEvents (G : Scan.Adj T) (s : Nat) (A : Holes) (L : AFSourceLayout.Layout) :=
  causalEvents T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
    (fun t=>geometryFromSlice t (layoutSlice L t)) 0 (trueSourceSites T.vertices.length L) (exactSourceInit G s A L) []

theorem exact_source_valid {T : RootedTree} {s : Nat} {A : Holes}
    (G : Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    let n:=T.vertices.length
    let es:=exactSourceEvents G s A L
    trimCap n (exactSourceInit G s A L) ∧ (exactSourceInit G s A L).length≤60*(n+1)*(n+1) ∧
    ∀ e∈es,trimCap n e.kept ∧ e.groups.ok n ∧ trimCap n e.out ∧
      (∀ v∈e.kept,Bridge.Word v.c) ∧ (0<e.index→statesBound n e.groups.P e.kept) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let fs:=exactSourceInit G s A L
  have hb:=source_lead_bounds vs va L eq
  have cap:=initial_after_bounds G vs va n rfl L.leading.length (L.leading.countP Layer.realHole)
    (sourceLeadHoles L) (sourceLeadTasks L) hb.1 hb.2.1 hb.2.2 (trueLeadFee L) trueLeadTriangle
    (exactOrdinaryRule trueLeadTriangle) (exact_ordinary_bound trueLeadTriangle)
  change trimCap n fs ∧ fs.length≤60*(n+1)*(n+1) at cap
  have cost:=true_initial_cost G vs ns va ha nmax L eq (exactOrdinaryRule trueLeadTriangle)
  have e:=exact_causal_all_cost vs va nmax L eq 0 L.units.length (by omega) fs cap.1 cost []
    (by simp [writesCap]) (by simp [WritesCost])
  have id:(List.range' 0 L.units.length).map (sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle)
        = trueSourceSites n L := by simp [trueSourceSites,sourceSites,List.range_eq_range']
  dsimp only at e
  rw [id] at e
  refine ⟨cap.1,cap.2,?_⟩
  intro v vm
  change v∈causalEvents n xs wins geom 0 (trueSourceSites n L) fs [] at vm
  obtain ⟨p,pm,eqv⟩:=List.mem_map.mp vm
  have h:=e p pm
  have keptcap:trimCap n v.kept:=by
    by_cases z:v.index=0
    · exact (exact_zero_kept n xs wins geom (trueSourceSites n L) fs [] cap.1 v vm z).2
    · rw [←eqv]
      have g:=h.2.2.2.2 (by rw [eqv];omega)
      exact fun l lm=>⟨g.2.1 l lm,g.2.2.1 l lm⟩
  rw [←eqv] at keptcap ⊢
  exact ⟨keptcap,h.2.2.1,h.2.2.2.1,h.2.1,h.2.2.2.2⟩

theorem exact_source_ticket_calls {T : RootedTree} {s : Nat} {A : Holes}
    (G : Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let es:=exactSourceEvents G s A L
    let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
    ∀ c∈geometryCalls n xs es geom,c.ok n wins := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let as:=trueSourceSites n L
  let fs:=exactSourceInit G s A L
  let es:=exactSourceEvents G s A L
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  have v:∀ e∈es,trimCap n e.kept ∧ e.groups.ok n ∧ trimCap n e.out ∧
      (∀ v∈e.kept,Bridge.Word v.c) ∧ (0<e.index→statesBound n e.groups.P e.kept):=
    (exact_source_valid G vs ns va ha nmax L eq).2.2
  have ef:es.map StageEvent.index=List.range' 0 as.length:=
    (exact_event_fields n xs wins geom 0 as fs []).1
  have nd:(es.map StageEvent.index).Nodup := by rw [ef];exact List.nodup_range'
  have al:as.length=xs.length:=by simp [as,trueSourceSites,sourceSites,xs,layout_schedule_length]
  have ec:∀ e∈es,e.index<xs.length ∧ trimCap n e.kept := by
    intro e em
    have r:=exact_event_index_range n xs wins geom 0 as fs [] e em
    rw [al] at r
    exact ⟨by omega,(v e em).1⟩
  change ∀ c∈geometryCalls n xs es geom,c.ok n wins
  intro c cm
  obtain ⟨t,tm,rfl⟩:=List.mem_map.mp cm
  have ex:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp tm
  have tp:=active_ticket_positive n xs es t ec actual ex.2.2
  have a:=ticket_inputs_bounded n xs es t nd (fun e em hp=>(v e em).2.2.2.2 hp) (by omega)
  refine geometry_call_ok n xs wins len es geom t ex.1 (geometry_from_slice_good n wins t (layoutSlice L t)
    (layout_slice_geom vs va nmax L eq t ex.1)) a.2.1 a.2.2 ?_
  intro u um
  obtain ⟨e,em,_,m,_⟩:=(ticket_input_member n xs es t u).mp um
  exact (v e em).2.2.2.1 u m

#print axioms exact_source_valid
#print axioms exact_source_ticket_calls


set_option maxHeartbeats 1800000 in
theorem full_charge_exact_causal (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
    let events:=exactSourceEvents G s A L
    let cs:=geometryCalls n xs events geometry
    let input:=(events.map fun e=>e.kept.length).sum
    let rows:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)≤50000000*(n+3)*(n+3) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let as:=trueSourceSites n L
  let fs:=exactSourceInit G s A L
  let es:=exactSourceEvents G s A L
  let cs:=geometryCalls n xs es geom
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  have plan:SitePlan n xs wins len 0 as :=
    layout_source_plan vs va L eq (trueStationPrefix L) (trueSiteFee L) trueTriangle
  have v:=exact_source_valid G vs ns va ha nmax L eq
  change trimCap n fs ∧ fs.length≤60*(n+1)*(n+1) ∧ _ at v
  have i:=exact_kept_bound n xs wins len geom as plan fs [] v.1 mass th ulen win
    (fun e em hp=>(v.2.2 e em).2.2.2.2 hp)
  have row:=exact_rows_bound n xs wins len geom as plan fs [] mass th ulen win
    (fun e em=>(v.2.2 e em).2.1)
  have input : (es.map fun e=>e.kept.length).sum≤16000*(n+1)*(n+1) := by
    have e:=Nat.mul_le_mul_right (n+1) (show n≤n+1 by omega)
    have e':=Nat.mul_le_mul_left 15912 e
    change (es.map fun e=>e.kept.length).sum≤15912*n*(n+1)+fs.length at i
    rw [Nat.mul_assoc] at i ⊢
    have z:=v.2.1
    rw [Nat.mul_assoc] at z
    omega
  have rows : (es.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)≤31977*(n+1)*(n+1) := by
    change (es.map fun e=>e.groups.rowBill).sum≤31941*n*(n+1) at row
    have e:=Nat.mul_le_mul_right (n+1) (show n≤n+1 by omega)
    have e':=Nat.mul_le_mul_left 31941 e
    simp only [Nat.mul_assoc] at row ⊢
    omega
  have init:(wholeFastLabels G s A).length≤3*(n+1)*(n+1) := whole_fast_labels_size G vs va
  have ob:=made_ordinary_literal n _ _ _ input rows init
  have tickets:cs.map TicketCall.ticket=actualPropagateTickets n xs (activeTicket n xs es) :=
    geometry_calls_exact n xs es geom
  have nd:(cs.map TicketCall.ticket).Nodup := by rw [tickets]; exact actual_propagate_nodup n xs _
  have sub:∀ c∈cs,c.ticket∈allTickets n xs := by
    intro c cm
    have e:c.ticket∈cs.map TicketCall.ticket:=List.mem_map.mpr ⟨c,cm,rfl⟩
    rw [tickets] at e
    exact ((actual_propagate_iff n xs _ c.ticket).mp e).1
  have co:∀ c∈cs,c.ok n wins:=exact_source_ticket_calls G vs ns va ha nmax L eq
  have q:=actual_ticket_calls n xs wins mass th len ulen win cs nd sub co
  exact full_charge_bound G vs ns va ha n rfl xs wins mass th ulen pos win len _ ob _ q.2.2 q.1 q.2.1

#print axioms full_charge_exact_causal

end P2775Temporal.AFBridge