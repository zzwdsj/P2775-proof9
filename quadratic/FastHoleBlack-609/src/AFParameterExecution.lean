import AFParameterCausal
namespace AFParameterExecution
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

def parameterEvents {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout) :=
  causalEvents C (layoutSchedule T.vertices.length L) (layoutWins L)
    (AFParameterGeometry.geometry C L) 0 (AFParameterGeometry.sites T.vertices.length C L)
    (AFParameterStart.init G s A C L) []
theorem parameter_source_valid {T : RootedTree} {s : Nat} {A : Holes}
    (G : Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (C:Nat) (hc:C≤T.vertices.length) (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    let n:=C
    let es:=parameterEvents G s A C L
    trimCap n (AFParameterStart.init G s A C L) ∧ (AFParameterStart.init G s A C L).length≤60*(n+1)*(n+1) ∧
    ∀ e∈es,trimCap n e.kept ∧ e.groups.ok n ∧ trimCap n e.out ∧
      (∀ v∈e.kept,Bridge.Word v.c) ∧ (0<e.index→statesBound n e.groups.P e.kept) := by
  let n:=C
  let xs:=layoutSchedule T.vertices.length L
  let wins:=layoutWins L
  let geom:=fun t=>AFParameterGeometry.geometry C L t
  let fs:=AFParameterStart.init G s A C L
  have cap:=AFParameterStart.init_bounds G s A C L
  change trimCap n fs ∧ fs.length≤60*(n+1)*(n+1) ∧ _ at cap
  have cost:=AFParameterCosts.param_initial_cost G vs ns va ha nmax L eq C hc (exactOrdinaryRule trueLeadTriangle)
  have e:=AFParameterCausal.parameter_causal_all_cost vs va nmax L eq C hc 0 L.units.length (by omega) fs cap.1 cost []
    (by simp [writesCap]) (by simp [WritesCost])
  have id:(List.range' 0 L.units.length).map (AFParameterGeometry.site T.vertices.length C L)
        = AFParameterGeometry.sites T.vertices.length C L := by simp [AFParameterGeometry.sites,List.range_eq_range']
  dsimp only at e
  rw [id] at e
  refine ⟨cap.1,cap.2.1,?_⟩
  intro v vm
  change v∈causalEvents n xs wins geom 0 (AFParameterGeometry.sites T.vertices.length C L) fs [] at vm
  obtain ⟨p,pm,eqv⟩:=List.mem_map.mp vm
  have h:=e p pm
  have keptcap:trimCap n v.kept:=by
    by_cases z:v.index=0
    · exact (exact_zero_kept n xs wins geom (AFParameterGeometry.sites T.vertices.length C L) fs [] cap.1 v vm z).2
    · rw [←eqv]
      have g:=h.2.2.2.2 (by rw [eqv];omega)
      exact fun l lm=>⟨g.2.1 l lm,g.2.2.1 l lm⟩
  rw [←eqv] at keptcap ⊢
  exact ⟨keptcap,h.2.2.1,h.2.2.2.1,h.2.1,h.2.2.2.2⟩

theorem parameter_source_ticket_calls {T : RootedTree} {s : Nat} {A : Holes}
    (G : Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (C:Nat) (hc:C≤T.vertices.length) (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    let n:=C
    let xs:=layoutSchedule T.vertices.length L
    let wins:=layoutWins L
    let es:=parameterEvents G s A C L
    let geom:=fun t=>AFParameterGeometry.geometry C L t
    ∀ c∈geometryCalls n xs es geom,c.ok n wins := by
  let n:=C
  let xs:=layoutSchedule T.vertices.length L
  let wins:=layoutWins L
  let geom:=fun t=>AFParameterGeometry.geometry C L t
  let as:=AFParameterGeometry.sites T.vertices.length C L
  let fs:=AFParameterStart.init G s A C L
  let es:=parameterEvents G s A C L
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  have v:∀ e∈es,trimCap n e.kept ∧ e.groups.ok n ∧ trimCap n e.out ∧
      (∀ v∈e.kept,Bridge.Word v.c) ∧ (0<e.index→statesBound n e.groups.P e.kept):=
    (parameter_source_valid G vs ns va ha nmax C hc L eq).2.2
  have ef:es.map StageEvent.index=List.range' 0 as.length:=
    (exact_event_fields n xs wins geom 0 as fs []).1
  have nd:(es.map StageEvent.index).Nodup := by rw [ef];exact List.nodup_range'
  have al:as.length=xs.length:=by simp [as,AFParameterGeometry.sites,xs,layout_schedule_length]
  have ec:∀ e∈es,e.index<xs.length ∧ trimCap n e.kept := by
    intro e em
    have r:=exact_event_index_range n xs wins geom 0 as fs [] e em
    rw [al] at r
    exact ⟨by omega,(v e em).1⟩
  change ∀ c∈geometryCalls n xs es geom,c.ok n wins
  intro c cm
  obtain ⟨t,tm,rfl⟩:=List.mem_map.mp cm
  have ex:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp tm
  have tp:=AFParameterGeometry.active_positive T.vertices.length C hc L es t (fun e em=>⟨by simpa [xs,layout_schedule_length] using (ec e em).1,(ec e em).2⟩) ex.2.2
  have a:=ticket_inputs_bounded n xs es t nd (fun e em hp=>(v e em).2.2.2.2 hp) (by omega)
  refine geometry_call_ok n xs wins len es geom t ex.1 (AFParameterGeometry.geometry_good vs va nmax L eq C t ex.1) a.2.1 a.2.2 ?_
  intro u um
  obtain ⟨e,em,_,m,_⟩:=(ticket_input_member n xs es t u).mp um
  exact (v e em).2.2.2.1 u m



theorem parameter_kept_bound (N n : Nat) (hc:n≤N) (xs : List SchedUnit) (wins : List Nat)
    (len:wins.length=xs.length) (geom : AFBridge.Ticket→TicketGeometry) (as : List SiteArgs)
    (plan:SitePlan n xs wins len 0 as) (f : List AFBridge.Label) (ws : List Bridge.Write)
    (fc:trimCap n f)
    (mass : (xs.map SchedUnit.w).sum≤N) (th : (xs.map SchedUnit.T).sum≤88*N)
    (ulen:xs.length≤N) (win:wins.sum≤6*N)
    (valid:∀ e∈causalEvents n xs wins geom 0 as f ws,0<e.index→statesBound n e.groups.P e.kept) :
    ((causalEvents n xs wins geom 0 as f ws).map fun e=>e.kept.length).sum≤15912*N*(n+1)+f.length := by
  let es:=causalEvents n xs wins geom 0 as f ws
  have ef:=exact_event_fields n xs wins geom 0 as f ws
  have el:=exact_event_length n xs wins geom 0 as f ws
  have pf:=site_plan_fields n xs wins len 0 as plan
  have pl:as.length≤xs.length := by by_cases z:as=[];simp [z];have h:=pf.1 z;omega
  have ww:=AFParamSchedule.width_parameter N n xs wins hc mass th len ulen win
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
    have total: (tail.map fun e=>e.groups.P).sum+tail.length≤884*N := by
      have w:=congrArg List.sum width
      simp only [List.sum_cons] at w
      omega
    have q:=Nat.mul_le_mul_left (18*(n+1)) total
    rw [List.length_map] at b
    have r: (18*(n+1))*(884*N)=15912*N*(n+1) := by
      calc
        _=(18*884)*(N*(n+1)):=by ac_rfl
        _=_:=by simp [Nat.mul_assoc]
    rw [r] at q
    simp only [List.map_cons,List.sum_cons]
    omega



#print axioms parameter_source_valid
#print axioms parameter_source_ticket_calls
#print axioms parameter_kept_bound
end AFParameterExecution

