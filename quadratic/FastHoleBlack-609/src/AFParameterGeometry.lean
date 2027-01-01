import AFParameterArms
import AFExactCausalLedger
import AFStageGeometry
namespace AFParameterGeometry
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open AFZeroSmall (LayerUnit layerRows)
variable {T:RootedTree}

-- Physical threshold schedule is unchanged. Only the storage cap and
-- artificial block-size budget use C. In production tasks/holes are clipped.
def site (N C:Nat) (L:AFSourceLayout.Layout) (i:Nat) : SiteArgs :=
  let a:=sourceSite N L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
  {a with P:=(siteWidths C (layoutSchedule N L) (layoutWins L)).getD i 0,
          midHoles:=min C a.midHoles,midTasks:=min C a.midTasks,
          endHoles:=min C a.endHoles,endTasks:=min C a.endTasks}

theorem site_width (N C:Nat) (L:AFSourceLayout.Layout) (i:Nat) (hi:i<L.units.length) :
  (site N C L i).P=(siteWidths C (layoutSchedule N L) (layoutWins L))[i]'(by
    simp [siteWidths,List.length_zipWith,layout_schedule_length,layoutWins,window_length];exact hi) := by
  have h:i<(siteWidths C (layoutSchedule N L) (layoutWins L)).length:=by
    simp [siteWidths,List.length_zipWith,layout_schedule_length,layoutWins,window_length];exact hi
  simp [site,List.getD,List.getElem?_eq_getElem h]

theorem site_good {s:Nat} {A:Holes} (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (shape:L.rows=rows T s A) (C:Nat) (i:Nat) (hi:i<L.units.length):
    (site T.vertices.length C L i).good C := by
  have h:=source_site_good vs va L shape (trueStationPrefix L) (trueSiteFee L) trueTriangle i hi
  exact ⟨h.1,h.2.1,h.2.2.1,Nat.min_le_left _ _,Nat.min_le_left _ _,Nat.min_le_left _ _,Nat.min_le_left _ _⟩

theorem site_mass (N C:Nat) (L:AFSourceLayout.Layout) (i:Nat) (hi:i<L.units.length) :
  (site N C L i).J+(site N C L i).r≤((layoutSchedule N L)[i]'(by rwa [layout_schedule_length])).w :=
  source_site_mass N L (trueStationPrefix L) (trueSiteFee L) trueTriangle i hi

def sites (N C:Nat) (L:AFSourceLayout.Layout) := (List.range L.units.length).map (site N C L)

theorem source_plan {s:Nat} {A:Holes} (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L:AFSourceLayout.Layout) (shape:L.rows=rows T s A) (C:Nat) :
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let len:wins.length=xs.length:=by simp [wins,xs,layoutWins,window_length,layout_schedule_length]
  SitePlan C xs wins len 0 (sites N C L) := by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  have len:wins.length=xs.length:=by simp [wins,xs,layoutWins,window_length,layout_schedule_length]
  have f (i fuel:Nat) (cap:i+fuel≤L.units.length) :
      SitePlan C xs wins len i ((List.range' i fuel).map (site N C L)) := by
    induction fuel generalizing i with
    | zero=>exact SitePlan.nil _
    | succ fuel ih=>
      have hi:i<L.units.length:=by omega
      have j:i<xs.length:=by rw [layout_schedule_length];exact hi
      rw [List.range'_succ,List.map_cons]
      exact SitePlan.cons j (site_width N C L i hi) (site_good vs va L shape C i hi)
        (site_mass N C L i hi) (ih (i+1) (by omega))
  simpa [sites,List.range_eq_range'] using f 0 L.units.length (by omega)

def clipSlice (C:Nat) (sl:Rows.Slice) : Rows.Slice :=
  {sl with holes:=fun i=>min (C:Int) (sl.holes i),tasks:=fun i=>min (C:Int) (sl.tasks i)}
def geometry (C:Nat) (L:AFSourceLayout.Layout) (t:AFBridge.Ticket) :=
  geometryFromSlice t (clipSlice C (layoutSlice L t))

theorem clip_slice_ok (C:Nat) (sl:Rows.Slice) (h:Rows.SliceOK sl) : Rows.SliceOK (clipSlice C sl) := by
  have e (i:Nat):Rows.sideCount (clipSlice C sl) i=Rows.sideCount sl i:=by induction i <;> simp_all [Rows.sideCount,clipSlice]
  exact ⟨h.finish,h.positions,h.increasing,by rw [e]; exact h.span,h.bounds,h.depths⟩

theorem geometry_good {s:Nat} {A:Holes} (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (shape:L.rows=rows T s A)
    (C:Nat) (t:AFBridge.Ticket) (tm:t∈allTickets C (layoutSchedule T.vertices.length L)) :
    (geometry C L t).good C (layoutWins L) t := by
  have q:=ticket_first_bound C (layoutSchedule T.vertices.length L) t tm
  rw [layout_schedule_length] at q
  apply geometry_from_slice_good
  refine ⟨clip_slice_ok C _ (source_slice_on_tree vs va nmax L shape t.2.2.1 t.2.2.2 (by omega) q.2),rfl,Int.min_le_left _ _,?_⟩
  intro i il ir
  exact layout_window_exact L t.2.2.1 t.2.2.2 i q.2 ir

theorem geometry_capacity (C:Nat) (L:AFSourceLayout.Layout) (t:AFBridge.Ticket) (i:Nat) :
    (geometry C L t).slice.holes i≤(C:Int) ∧ (geometry C L t).slice.tasks i≤(C:Int) :=
  ⟨Int.min_le_left _ _,Int.min_le_left _ _⟩

theorem geometry_last (C:Nat) (L:AFSourceLayout.Layout) (t:AFBridge.Ticket) (d:Int) (hd:0≤d) :
    (geometry C L t).template.park.last d≤d := geometry_from_slice_last t _ d hd

theorem gap_bound (N C:Nat) (hc:C≤N) (L:AFSourceLayout.Layout) (t:AFBridge.Ticket)
    (tm:t∈allTickets C (layoutSchedule N L)) (non:t.2.2.1+1<t.2.2.2) :
    ∀ d∈sliceGaps (clipSlice C (layoutSlice L t)),8*d<t.2.1 := by
  let xs:=layoutSchedule N L
  let sl:=clipSlice C (layoutSlice L t)
  have maps:=layout_schedule_maps N L
  have actual:xs.map SchedUnit.T=thresholds N (xs.map SchedUnit.w):=by rw [maps.1];exact maps.2.1
  obtain ⟨K,km,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨b,bm,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨k,kk,rfl⟩:=List.mem_map.mp tm
  have kp:1≤K ∧ K≤C:=(scale_props C).1 K km
  have kb:K≤k:=(inventory_in_span C K k kp.1 kp.2).mp kk |>.1
  have B:K≤budget C K:=(budget_spec C K kp.2 kp.1).2.1
  have bl:=partition_bounds (schedule_partition B xs).1 b bm
  intro d dm
  obtain ⟨i,im,rfl⟩:=List.mem_map.mp dm
  have ir:i<b.last-b.first:=List.mem_range.mp im
  have li:b.first+i<xs.length:=by omega
  let u:=xs[b.first+i]'li
  have rd:xs[b.first+i]?=some u:=List.getElem?_eq_getElem li
  have j0:b.first+i<L.units.length:=by simpa [xs,layout_schedule_length] using li
  have i0:i<(L.units.drop b.first).length:=by simp;omega
  have d0:=source_pos_step (L.units.drop b.first) i i0
  have eq0:(L.units.drop b.first)[i]=L.units[b.first+i]:=by
    have e:=List.getElem?_drop (xs:=L.units) (i:=b.first) (j:=i)
    rw [List.getElem?_eq_getElem i0,List.getElem?_eq_getElem j0] at e
    exact Option.some.inj e
  obtain ⟨v,vm,vw,_,_⟩:=layout_schedule_fields N L (b.first+i) j0
  rw [rd] at vm
  have e:u=v:=Option.some.inj vm
  have g:sourcePos (L.units.drop b.first) (i+1)-sourcePos (L.units.drop b.first) i≤u.w:=by
    rw [d0,Nat.add_sub_cancel_left,eq0,e,vw]
    unfold LayerUnit.weight
    omega
  have p:=nonsingleton_light N K (budget C K) k xs actual (by omega) kb b bm non (b.first+i) u (by omega) (by omega) rd
  change 8*(sourcePos (L.units.drop b.first) (i+1)-sourcePos (L.units.drop b.first) i)<k
  omega

theorem active_positive (N C:Nat) (hc:C≤N) (L:AFSourceLayout.Layout) (es:List StageEvent) (t:AFBridge.Ticket)
    (caps:∀ e∈es,e.index<L.units.length ∧ trimCap C e.kept)
    (act:activeTicket C (layoutSchedule N L) es t=true) : 8≤t.2.2.1 := by
  let xs:=layoutSchedule N L
  cases z:ticketInput C xs es t with
  | nil=>change activeTicket C xs es t=true at act;simp [activeTicket,z] at act
  | cons v vs=>
    have vm:v∈ticketInput C xs es t:=by simp [z]
    obtain ⟨e,em,eq,vm,fm⟩:=(ticket_input_member C xs es t v).mp vm
    have ec:=caps e em
    have vc:=ec.2 v vm
    by_cases h:8≤t.2.2.1
    · exact h
    have hi:e.index<8:=by omega
    obtain ⟨u,um,_,_,th⟩:=layout_schedule_fields N L e.index ec.1
    have th':u.T=N:=by
      have q:=AFStageGeometry.threshold_exact N (layoutWeights L) e.index (by simpa [layoutWeights] using ec.1)
      simp [hi] at q
      exact Option.some.inj (th.symm.trans q)
    unfold ticketFilter at fm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fm
    have g:segmentEligible C xs e.index v=true:=fm.2
    unfold segmentEligible at g
    simp only [decide_eq_true_eq] at g
    have p:stageEnd C xs e.index v=0:=by
      unfold stageEnd smallStock
      have h: key v.v≤(u.T:Int):=by omega
      change xs[e.index]?=some u at um
      simp [um,h,th',show key v.v≤(N:Int) by omega]
    omega

#print axioms source_plan
#print axioms geometry_good
#print axioms geometry_capacity
#print axioms gap_bound
#print axioms active_positive
end AFParameterGeometry

