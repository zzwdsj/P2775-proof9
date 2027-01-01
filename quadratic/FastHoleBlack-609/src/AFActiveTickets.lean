import AFActualTicket
namespace P2775Temporal.AFBridge

def ticketFilter (n : Nat) (xs : List SchedUnit) (t : Ticket) (e : StageEvent) (v : Label) : Bool :=
  decide (key v.v=(t.2.1:Int) ∧ stageEnd n xs e.index v=t.2.2.2) &&
  segmentEligible n xs e.index v

def ticketEventInput (n : Nat) (xs : List SchedUnit) (t : Ticket) (e : StageEvent) :=
  if e.index=t.2.2.1 then e.kept.filter (ticketFilter n xs t e) else []

def ticketInput (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (t : Ticket) :=
  es.flatMap (ticketEventInput n xs t)

def activeTicket (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (t : Ticket) :=
  !(ticketInput n xs es t).isEmpty

theorem eligible_kept (n : Nat) (xs : List SchedUnit) (wins : List Nat) (i : Nat) (v : Label)
    (h:segmentEligible n xs i v=true) : ordinaryKeep n xs wins i v=true := by
  unfold segmentEligible at h
  simp only [decide_eq_true_eq] at h
  unfold ordinaryKeep
  simp [show 0<stageEnd n xs i v by omega]

theorem ticket_input_before_keep (n : Nat) (xs : List SchedUnit) (wins : List Nat) (i : Nat)
    (t : Ticket) (g : OrdinaryGroups) (f q : List Label) :
    ((keptStage n xs wins i f q).filter (ticketFilter n xs t ⟨i,[],g,[]⟩)) =
    ((preStage n i f q).filter (ticketFilter n xs t ⟨i,[],g,[]⟩)) := by
  unfold keptStage
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  by_cases e:ticketFilter n xs t ⟨i,[],g,[]⟩ v=true
  · have h:segmentEligible n xs i v=true := by
      unfold ticketFilter at e
      simp only [Bool.and_eq_true,decide_eq_true_eq] at e
      exact e.2
    simp [e,eligible_kept n xs wins i v h]
  · have z:ticketFilter n xs t ⟨i,[],g,[]⟩ v=false := Bool.eq_false_iff.mpr e
    simp [z]

theorem run_sites_indices (n : Nat) (xs : List SchedUnit) (wins : List Nat) (sel : SelectorRule)
    (i : Nat) (as : List SiteArgs) (qs : List (List Label)) (len:as.length=qs.length) (f : List Label) :
    (runSites n xs wins sel i as qs f).map StageEvent.index=List.range' i as.length := by
  induction as generalizing i qs f with
  | nil=>simp [runSites]
  | cons a as ih=>
    cases qs with
    | nil=>simp at len
    | cons q qs=>
      have e:=ih (i+1) qs (by simpa using len) (siteAfter a (keptStage n xs wins i f q) sel)
      simp [runSites,List.range'_succ,e]

theorem ticket_input_single (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (t : Ticket)
    (nd:(es.map StageEvent.index).Nodup) (e : StageEvent) (m:e∈es) (eq:e.index=t.2.2.1) :
    ticketInput n xs es t=e.kept.filter (ticketFilter n xs t e) := by
  induction es with
  | nil=>simp at m
  | cons x xs₀ ih=>
    simp only [List.map_cons,List.nodup_cons] at nd
    have z:(ticketInput n xs (x::xs₀) t)=ticketEventInput n xs t x++ticketInput n xs xs₀ t:=rfl
    rw [z]
    rcases List.mem_cons.mp m with rfl|m
    · have ne:∀ a∈xs₀,a.index≠t.2.2.1 := by
        intro a am h
        apply nd.1
        rw [eq,←h]
        exact List.mem_map.mpr ⟨a,am,rfl⟩
      have nil:(ticketInput n xs xs₀ t)=[] := by
        unfold ticketInput
        apply List.flatMap_eq_nil_iff.mpr
        intro a am
        simp [ticketEventInput,ne a am]
      simp [ticketEventInput,eq,nil]
    · have ne:x.index≠t.2.2.1 := by
        intro h
        apply nd.1
        rw [h,←eq]
        exact List.mem_map.mpr ⟨e,m,rfl⟩
      simp [ticketEventInput,ne,ih nd.2 m]

theorem ticket_input_member (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (t : Ticket)
    (v : Label) :
    v∈ticketInput n xs es t ↔ ∃ e∈es,e.index=t.2.2.1 ∧ v∈e.kept ∧
      ticketFilter n xs t e v=true := by
  unfold ticketInput
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e,em,m⟩
    unfold ticketEventInput at m
    split at m
    · exact ⟨e,em,‹_›,(List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩
    · simp at m
  · rintro ⟨e,em,eq,vm,fm⟩
    exact ⟨e,em,by simp [ticketEventInput,eq,vm,fm]⟩

theorem active_has_event (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (t : Ticket)
    (act:activeTicket n xs es t=true) : ∃ e∈es,e.index=t.2.2.1 := by
  unfold activeTicket at act
  cases l:ticketInput n xs es t with
  | nil=>simp [l] at act
  | cons v vs=>
    have m:v∈ticketInput n xs es t := by simp [l]
    obtain ⟨e,em,eq,_,_⟩:=(ticket_input_member n xs es t v).mp m
    exact ⟨e,em,eq⟩

theorem ticket_inputs_bounded (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (t : Ticket)
    (nd:(es.map StageEvent.index).Nodup)
    (valid:∀ e∈es,0<e.index→statesBound n e.groups.P e.kept)
    (pos:0<t.2.2.1) :
    DistinctKeys (ticketInput n xs es t) ∧
      (∀ v∈ticketInput n xs es t,Valid v.v ∧ key v.v=(t.2.1:Int) ∧ v.v.b≤(n:Int)) ∧
      (ticketInput n xs es t).length≤9*(n+1) := by
  by_cases a:activeTicket n xs es t=true
  · obtain ⟨e,em,eq⟩:=active_has_event n xs es t a
    have h:=valid e em (by omega)
    rw [ticket_input_single n xs es t nd e em eq]
    have du:DistinctKeys (e.kept.filter (ticketFilter n xs t e)) := List.Pairwise.filter _ h.1
    have vc:∀ v∈e.kept.filter (ticketFilter n xs t e),Valid v.v ∧ key v.v=(t.2.1:Int) ∧ v.v.b≤(n:Int) := by
      intro v vm
      obtain ⟨m,ev⟩:=List.mem_filter.mp vm
      unfold ticketFilter at ev
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ev
      have k: key v.v=(t.2.1:Int) := ev.1.1
      exact ⟨h.2.1 v m,k,(h.2.2.1 v m).2⟩
    exact ⟨du,vc,fixed_inventory_slots n t.2.1 _ du (fun v m=>(vc v m).1) (fun v m=>(vc v m).2)⟩
  · have h:ticketInput n xs es t=[] := by
      cases z:ticketInput n xs es t with
      | nil=>rfl
      | cons v vs=>simp [activeTicket,z] at a
    rw [h]
    simp [DistinctKeys]

#print axioms eligible_kept
#print axioms ticket_input_before_keep
#print axioms run_sites_indices
#print axioms ticket_input_single
#print axioms ticket_input_member
#print axioms active_has_event
#print axioms ticket_inputs_bounded

theorem run_site_kept_caps (n : Nat) (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (sel : SelectorRule) (i : Nat) (as : List SiteArgs) (qs : List (List Label))
    (h:SiteSchedule n xs wins len i as qs) (f : List Label) (cap:trimCap n f) :
    ∀ e∈runSites n xs wins sel i as qs f,e.index<xs.length ∧ trimCap n e.kept := by
  induction h generalizing f with
  | nil=>simp [runSites]
  | @cons i a as q qs hi P good w qc tail ih =>
    let fs:=keptStage n xs wins i f q
    let groups:=siteGroups a fs sel
    let out:=siteAfter a fs sel
    have e:=actual_stage_ok n xs wins i hi len f q cap qc a P good sel
    change groups.ok n ∧ trimCap n out at e
    intro v m
    change v∈⟨i,fs,groups,out⟩::runSites n xs wins sel (i+1) as qs out at m
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨hi,?_⟩
      intro v vm
      exact pre_stage_cap n i f q cap qc v (List.mem_filter.mp vm).1
    · exact ih out e.2 v m

theorem active_ticket_positive (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (t : Ticket)
    (caps:∀ e∈es,e.index<xs.length ∧ trimCap n e.kept)
    (actual:xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (a:activeTicket n xs es t=true) : 8≤t.2.2.1 := by
  cases l:ticketInput n xs es t with
  | nil=>simp [activeTicket,l] at a
  | cons v vs=>
    have m:v∈ticketInput n xs es t := by simp [l]
    obtain ⟨e,em,eq,vm,fm⟩:=(ticket_input_member n xs es t v).mp m
    have ec:=caps e em
    have vc:=ec.2 v vm
    unfold ticketFilter at fm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fm
    by_cases z:8≤t.2.2.1
    · exact z
    · have h:=first_e_early_no_segment n xs e.index ec.1 (by omega) actual v vc.2.1
      rw [h] at fm
      simp at fm

theorem all_active_bounds (n : Nat) (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (sel : SelectorRule) (as : List SiteArgs) (qs : List (List Label))
    (h:SiteSchedule n xs wins len 0 as qs) (f : List Label) (cap:trimCap n f)
    (actual:xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (t : Ticket) (act:activeTicket n xs (runSites n xs wins sel 0 as qs f) t=true) :
    DistinctKeys (ticketInput n xs (runSites n xs wins sel 0 as qs f) t) ∧
      (∀ v∈ticketInput n xs (runSites n xs wins sel 0 as qs f) t,
        Valid v.v ∧ key v.v=(t.2.1:Int) ∧ v.v.b≤(n:Int)) ∧
      (ticketInput n xs (runSites n xs wins sel 0 as qs f) t).length≤9*(n+1) := by
  have ll:=site_schedule_len n xs wins len 0 as qs h
  have eq:=run_sites_indices n xs wins sel 0 as qs ll.1 f
  have nd:((runSites n xs wins sel 0 as qs f).map StageEvent.index).Nodup := by rw [eq]; exact List.nodup_range'
  have v:=run_sites_valid n xs wins len sel 0 as qs h f cap
  have e:=run_site_kept_caps n xs wins len sel 0 as qs h f cap
  have pos:=active_ticket_positive n xs (runSites n xs wins sel 0 as qs f) t e actual act
  exact ticket_inputs_bounded n xs _ t nd (fun e em ip=>(v e em).2.2 ip) (by omega)

def segmentColumns (input : List Label) :=
  stableRadix (fun v=>v.v.b) input.reverse

def bridgeOfLabel (v : Label) : Bridge.State := ⟨v.v.a,v.v.l,v.v.b,v.c⟩

def ticketBase (template : Bridge.Batch) (input : List Label) : Bridge.Batch :=
  {template with m:=(segmentColumns input).length, f:=fun j=>
     ((segmentColumns input)[j]?.map bridgeOfLabel).getD (template.f j)}

theorem segment_columns_length (input : List Label) :
    (segmentColumns input).length=input.length := by simp [segmentColumns,stable_radix_length]

theorem segment_columns_mem (input : List Label) (v : Label) :
    v∈segmentColumns input ↔ v∈input := by simp [segmentColumns,stable_radix_member]

theorem segment_columns_sorted (input : List Label) :
    (segmentColumns input).Pairwise (fun u v=>u.v.b≤v.v.b) := stable_radix_sorted _ _

theorem base_columns (template : Bridge.Batch) (input : List Label) (k : Nat)
    (fix:template.park.k=(k:Int)) (valid:∀ v∈input,key v.v=(k:Int) ∧ Bridge.Word v.c) :
    Rows.Columns (ticketBase template input) := by
  constructor
  · intro j hj
    change j<(segmentColumns input).length at hj
    have v:=valid (segmentColumns input)[j] ((segment_columns_mem input _).mp (List.getElem_mem hj))
    unfold ticketBase
    simp only [List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some,bridgeOfLabel,fix]
    exact v.1
  · intro j hj
    change j<(segmentColumns input).length at hj
    have v:=valid (segmentColumns input)[j] ((segment_columns_mem input _).mp (List.getElem_mem hj))
    simpa [ticketBase,List.getElem?_eq_getElem hj,bridgeOfLabel] using v.2
  · intro j hj
    change j+1<(segmentColumns input).length at hj
    have jh:j<(segmentColumns input).length := by omega
    have z:=List.pairwise_iff_getElem.mp (segment_columns_sorted input) j (j+1) jh hj (by omega)
    simpa [ticketBase,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem jh,bridgeOfLabel] using z

#print axioms run_site_kept_caps
#print axioms active_ticket_positive
#print axioms all_active_bounds
#print axioms segment_columns_length
#print axioms segment_columns_mem
#print axioms segment_columns_sorted
#print axioms base_columns

end P2775Temporal.AFBridge