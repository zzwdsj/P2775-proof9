import AFConcreteSchedule
namespace P2775Temporal.AFBridge

open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

def preStage (n i : Nat) (f inbox : List Label) :=
  if i=0 then f else trimLabels n (compress (inbox++f))

def keptStage (n : Nat) (xs : List SchedUnit) (wins : List Nat) (i : Nat) (f inbox : List Label) :=
  (preStage n i f inbox).filter (ordinaryKeep n xs wins i)

theorem pre_stage_cap (n i : Nat) (f inbox : List Label) (fc:trimCap n f) (ic:trimCap n inbox) :
    trimCap n (preStage n i f inbox) := by
  unfold preStage
  split
  · exact fc
  · have h:trimCap n (compress (inbox++f)) := by
      intro v m
      rcases List.mem_append.mp (compress_sound m) with m|m
      · exact ic v m
      · exact fc v m
    exact trim_labels_good n _ h

theorem pre_stage_distinct (n i : Nat) (f inbox : List Label) (ip:0<i) :
    DistinctKeys (preStage n i f inbox) := by
  unfold preStage
  rw [if_neg (by omega : i≠0)]
  exact trim_labels_distinct n _ (compress_unique _)

theorem kept_stage_cap (n : Nat) (xs : List SchedUnit) (wins : List Nat) (i : Nat)
    (hi:i<xs.length) (len:wins.length=xs.length)
    (f inbox : List Label) (fc:trimCap n f) (ic:trimCap n inbox) :
    inputCap n ((siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi))
      (keptStage n xs wins i f inbox) := by
  have h:=pre_stage_cap n i f inbox fc ic
  refine ⟨?_,?_,?_⟩
  · intro v m; exact (h v (List.mem_filter.mp m).1).1
  · intro v m; exact (h v (List.mem_filter.mp m).1).2
  · intro v m
    obtain ⟨vm,keep⟩:=List.mem_filter.mp m
    have q:=h v vm
    exact keep_actual_band n xs wins len i hi v q.1 q.2.1 q.2.2 keep

theorem kept_stage_states (n : Nat) (xs : List SchedUnit) (wins : List Nat) (i : Nat)
    (ip:0<i) (hi:i<xs.length) (len:wins.length=xs.length)
    (f inbox : List Label) (fc:trimCap n f) (ic:trimCap n inbox) :
    statesBound n ((siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi))
      (keptStage n xs wins i f inbox) :=
  ⟨List.Pairwise.filter _ (pre_stage_distinct n i f inbox ip),kept_stage_cap n xs wins i hi len f inbox fc ic⟩

theorem initial_keep_count (n : Nat) (xs : List SchedUnit) (wins : List Nat) (f inbox : List Label) :
    (keptStage n xs wins 0 f inbox).length≤f.length := by
  unfold keptStage preStage
  simp only [if_true]
  exact List.length_filter_le _ _

theorem actual_stage_ok (n : Nat) (xs : List SchedUnit) (wins : List Nat) (i : Nat)
    (hi:i<xs.length) (len:wins.length=xs.length)
    (f inbox : List Label) (fc:trimCap n f) (ic:trimCap n inbox)
    (a : SiteArgs) (P:a.P=(siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi))
    (ag:a.good n) (sel : SelectorRule) :
    let fs:=keptStage n xs wins i f inbox
    (siteGroups a fs sel).ok n ∧ trimCap n (siteAfter a fs sel) := by
  have q:=kept_stage_cap n xs wins i hi len f inbox fc ic
  rw [←P] at q
  exact ⟨site_groups_ok n a _ sel ag q,(site_after_good n a _ sel ag q).2⟩

theorem first_e_cap (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) :
    trimCap T.vertices.length (wholeFastLabels G s A) := by
  have cap:=Scan.capacity_totals (A:=A) vs va
  dsimp only at cap
  intro v m
  have e:∃ a l b : Nat,v.v=⟨a,l,b⟩ := by
    unfold wholeFastLabels readLabels at m
    obtain ⟨l,lm,m⟩:=List.mem_flatMap.mp m
    obtain ⟨a,am,m⟩:=List.mem_flatMap.mp m
    obtain ⟨b,bm,e⟩:=List.mem_filterMap.mp m
    cases c:getE (wholeFastE G s A) ⟨l,a,b⟩ with
    | none=>simp [c] at e
    | some fee=>simp [c] at e; rw [←e]; exact ⟨a,l,b,rfl⟩
  obtain ⟨a,l,b,eq⟩:=e
  have ep:v=Label.mk ⟨a,l,b⟩ v.c := by cases v; simp_all
  rw [ep] at m
  unfold wholeFastLabels at m
  have c:=(read_label_exact (wholeFastE G s A) (entryN T s A)
    ((rows T s A).map targets).sum ((rows T s A).map holes).sum a l b v.c).mp m
  rw [eq]
  simp [Valid,key]
  omega

theorem first_e_keep_size (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (xs : List SchedUnit) (wins : List Nat) (inbox : List Label) :
    (keptStage T.vertices.length xs wins 0 (wholeFastLabels G s A) inbox).length≤
      3*(T.vertices.length+1)*(T.vertices.length+1) :=
  Nat.le_trans (initial_keep_count _ _ _ _ _) (whole_fast_labels_size G vs va)

theorem first_e_early_no_segment (n : Nat) (xs : List SchedUnit) (i : Nat)
    (hi:i<xs.length) (early:i<8)
    (actual:xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (v : Label) (cap:key v.v≤(n:Int)) : segmentEligible n xs i v=false := by
  have hw : (xs.map SchedUnit.w)[i]?=some xs[i].w := by
    rw [List.getElem?_map,List.getElem?_eq_getElem hi]; rfl
  have ht : (thresholds n (xs.map SchedUnit.w))[i]?=some xs[i].T := by
    rw [←actual,List.getElem?_map,List.getElem?_eq_getElem hi]; rfl
  have e:=thresholds_site n (xs.map SchedUnit.w) i xs[i].w xs[i].T (by simpa) hw ht
  have q:=e.1 early
  have sm:smallStock xs i v=true := by
    unfold smallStock List.getD
    rw [List.getElem?_map,List.getElem?_eq_getElem hi]
    simp [q,cap]
  unfold segmentEligible stageEnd
  simp [sm]

#print axioms pre_stage_cap
#print axioms pre_stage_distinct
#print axioms kept_stage_cap
#print axioms kept_stage_states
#print axioms initial_keep_count
#print axioms actual_stage_ok
#print axioms first_e_cap
#print axioms first_e_keep_size
#print axioms first_e_early_no_segment

inductive SiteSchedule (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (len:wins.length=xs.length) : Nat→List SiteArgs→List (List Label)→Prop
  | nil (i : Nat) : SiteSchedule n xs wins len i [] []
  | cons {i : Nat} {a : SiteArgs} {as : List SiteArgs} {q : List Label} {qs : List (List Label)}
      (hi:i<xs.length) (P:a.P=(siteWidths n xs wins)[i]'(by simp [siteWidths,List.length_zipWith,len]; exact hi))
      (good:a.good n) (w:a.J+a.r≤xs[i].w) (cap:trimCap n q)
      (tail:SiteSchedule n xs wins len (i+1) as qs) :
      SiteSchedule n xs wins len i (a::as) (q::qs)

structure StageEvent where
  index : Nat
  kept : List Label
  groups : OrdinaryGroups
  out : List Label

def runSites (n : Nat) (xs : List SchedUnit) (wins : List Nat) (sel : SelectorRule) :
    Nat→List SiteArgs→List (List Label)→List Label→List StageEvent
  | i,a::as,q::qs,f=>
    let kept:=keptStage n xs wins i f q
    let groups:=siteGroups a kept sel
    let out:=siteAfter a kept sel
    ⟨i,kept,groups,out⟩::runSites n xs wins sel (i+1) as qs out
  | _,_,_,_=>[]

theorem run_sites_valid (n : Nat) (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (sel : SelectorRule) (i : Nat) (as : List SiteArgs) (qs : List (List Label))
    (h:SiteSchedule n xs wins len i as qs) (f : List Label) (cap:trimCap n f) :
    ∀ e∈runSites n xs wins sel i as qs f,e.groups.ok n ∧ trimCap n e.out ∧
      (0<e.index→statesBound n e.groups.P e.kept) := by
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
    · refine ⟨e.1,e.2,?_⟩
      intro ip
      have b:=kept_stage_states n xs wins i ip hi len f q cap qc
      rw [←P] at b
      exact b
    · exact ih out e.2 v m

theorem run_sites_group_widths (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (sel : SelectorRule) (i : Nat) (as : List SiteArgs) (qs : List (List Label))
    (len:as.length=qs.length) (f : List Label) :
    (runSites n xs wins sel i as qs f).map (fun e=>e.groups.P)=as.map SiteArgs.P := by
  induction as generalizing i qs f with
  | nil=>simp [runSites]
  | cons a as ih=>
    cases qs with
    | nil=>simp at len
    | cons q qs=>
      have e:=ih (i+1) qs (by simpa using len) (siteAfter a (keptStage n xs wins i f q) sel)
      simp [runSites,e,siteGroups]

theorem run_sites_group_mass (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (sel : SelectorRule) (i : Nat) (as : List SiteArgs) (qs : List (List Label))
    (len:as.length=qs.length) (f : List Label) :
    (runSites n xs wins sel i as qs f).map (fun e=>e.groups.J+e.groups.r)=as.map (fun a=>a.J+a.r) := by
  induction as generalizing i qs f with
  | nil=>simp [runSites]
  | cons a as ih=>
    cases qs with
    | nil=>simp at len
    | cons q qs=>
      have e:=ih (i+1) qs (by simpa using len) (siteAfter a (keptStage n xs wins i f q) sel)
      simp [runSites,e,siteGroups]

theorem rounds_count_unconditional (p : Round2.Priority) (t : Round2.Tables) (n m k : Nat) :
    (Round2.rounds p t n m k).calls.length≤k*n := by
  induction k with
  | zero=>simp [Round2.rounds]
  | succ k ih=>
    have q : (Round2.changed (Round2.rounds p t n m k).prev (Round2.budget p t n m k).atRow n).length≤n := by
      unfold Round2.changed
      exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
    unfold Round2.rounds
    dsimp only
    rw [List.length_append,Nat.succ_mul]
    omega

theorem four_count_unconditional (A : Audit.Matrix) (p : Round2.Priority) (n m : Nat) :
    (Round2.selectFour A p n m).calls.length≤4*n := by
  unfold Round2.selectFour
  split
  · simp
  · exact rounds_count_unconditional p (Round2.prepare A n m) n m 4

def fullSelectorRule (A : CurveRun→BatchGroup→Audit.Matrix)
    (p : CurveRun→Round2.Priority) : SelectorRule :=
  fun r g=>(Round2.selectFour (A r g) (p r) (groupWidth g) r.items.length).calls

theorem full_selector_bound (A : CurveRun→BatchGroup→Audit.Matrix) (p : CurveRun→Round2.Priority) :
    selectorBound (fullSelectorRule A p) :=
  fun r g=>four_count_unconditional _ _ _ _

#print axioms run_sites_valid
#print axioms run_sites_group_widths
#print axioms run_sites_group_mass
#print axioms rounds_count_unconditional
#print axioms four_count_unconditional
#print axioms full_selector_bound

theorem sublist_nat_sum {xs ys : List Nat} (h : xs.Sublist ys) : xs.sum≤ys.sum := by
  induction h with
  | slnil=>simp
  | cons a h ih=>simp; omega
  | cons₂ a h ih=>simp; omega

theorem site_schedule_len (n : Nat) (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (i : Nat) (as : List SiteArgs) (qs : List (List Label)) (h:SiteSchedule n xs wins len i as qs) :
    as.length=qs.length ∧ i+as.length≤max i xs.length := by
  induction h with
  | nil i=>simp; omega
  | cons hi P good w cap tail ih=>simp; omega

theorem site_schedule_widths (n : Nat) (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (i : Nat) (as : List SiteArgs) (qs : List (List Label)) (h:SiteSchedule n xs wins len i as qs) :
    as.map SiteArgs.P=((siteWidths n xs wins).drop i).take as.length := by
  induction h with
  | nil=>simp
  | @cons i a as q qs hi P good w cap tail ih=>
    simp only [List.map_cons,List.length_cons]
    rw [List.drop_eq_getElem_cons (by simp [siteWidths,List.length_zipWith,len]; exact hi),
      List.take_succ_cons,←ih,←P]

theorem site_schedule_mass (n : Nat) (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (i : Nat) (as : List SiteArgs) (qs : List (List Label)) (h:SiteSchedule n xs wins len i as qs) :
    (as.map (fun a=>a.J+a.r)).sum≤(((xs.drop i).take as.length).map SchedUnit.w).sum := by
  induction h with
  | nil=>simp
  | @cons i a as q qs hi P good w cap tail ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [List.drop_eq_getElem_cons hi,List.take_succ_cons,List.map_cons,List.sum_cons]
    omega

theorem run_sites_length (n : Nat) (xs : List SchedUnit) (wins : List Nat) (sel : SelectorRule)
    (i : Nat) (as : List SiteArgs) (qs : List (List Label)) (len:as.length=qs.length) (f : List Label) :
    (runSites n xs wins sel i as qs f).length=as.length := by
  induction as generalizing qs i f with
  | nil=>simp [runSites]
  | cons a as ih=>
    cases qs with
    | nil=>simp at len
    | cons q qs=>
      have q:=ih (i+1) qs (by simpa using len) (siteAfter a (keptStage n xs wins i f q) sel)
      simp [runSites,q]

theorem run_sites_rows_bound (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (sel : SelectorRule) (i : Nat) (as : List SiteArgs) (qs : List (List Label))
    (len:wins.length=xs.length) (h:SiteSchedule n xs wins len i as qs)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen:xs.length≤n) (win:wins.sum≤6*n) (iCap:i≤xs.length)
    (f : List Label) (cap:trimCap n f) :
    ((runSites n xs wins sel i as qs f).map (fun e=>e.groups.rowBill)).sum≤31941*n*(n+1) := by
  let events:=runSites n xs wins sel i as qs f
  let groups:=events.map StageEvent.groups
  have v:=run_sites_valid n xs wins len sel i as qs h f cap
  have g:(∀ g∈groups,g.ok n) := by
    intro a m
    obtain ⟨e,em,rfl⟩:=List.mem_map.mp m
    exact (v e em).1
  have ll:=site_schedule_len n xs wins len i as qs h
  have width:=width_sum n xs wins mass th len ulen win
  have w0:=site_schedule_widths n xs wins len i as qs h
  have w1:(as.map SiteArgs.P).sum≤(siteWidths n xs wins).sum := by
    rw [w0]
    exact sublist_nat_sum ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have w2:=site_schedule_mass n xs wins len i as qs h
  have w3:=sublist_nat_sum (((List.take_sublist as.length (xs.drop i)).trans (List.drop_sublist i xs)).map SchedUnit.w)
  have w:(as.map (fun a=>a.J+a.r)).sum≤n := by omega
  have q:=run_sites_group_widths n xs wins sel i as qs ll.1 f
  have r:=run_sites_group_mass n xs wins sel i as qs ll.1 f
  have l:=run_sites_length n xs wins sel i as qs ll.1 f
  change events.length=as.length at l
  have B:=ordinary_rows_total n groups g
    (by unfold groups; rw [List.map_map]; change (events.map (fun e=>e.groups.P)).sum≤_; rw [q]; omega)
    (by unfold groups; rw [List.map_map]; change (events.map (fun e=>e.groups.J+e.groups.r)).sum≤_; rw [r]; exact w)
    (by unfold groups; rw [List.length_map,l]; omega)
  unfold groups at B
  rw [List.map_map] at B
  exact B

theorem run_sites_band (n : Nat) (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (sel : SelectorRule) (i : Nat) (as : List SiteArgs) (qs : List (List Label))
    (h:SiteSchedule n xs wins len i as qs) (ip:0<i) (f : List Label) (cap:trimCap n f) :
    BandSchedule n (as.map SiteArgs.P) ((runSites n xs wins sel i as qs f).map StageEvent.kept) := by
  induction h generalizing f with
  | nil=>exact BandSchedule.nil
  | @cons i a as q qs hi P good w qc tail ih =>
    let fs:=keptStage n xs wins i f q
    let out:=siteAfter a fs sel
    have b:=kept_stage_states n xs wins i ip hi len f q cap qc
    rw [←P] at b
    have e:=actual_stage_ok n xs wins i hi len f q cap qc a P good sel
    exact BandSchedule.cons b (ih (by omega) out e.2)

theorem run_sites_kept_bound (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (sel : SelectorRule) (i : Nat) (as : List SiteArgs) (qs : List (List Label))
    (len:wins.length=xs.length) (h:SiteSchedule n xs wins len i as qs)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen:xs.length≤n) (win:wins.sum≤6*n) (iCap:i≤xs.length) (ip:0<i)
    (f : List Label) (cap:trimCap n f) :
    ((runSites n xs wins sel i as qs f).map (fun e=>e.kept.length)).sum≤15912*n*(n+1) := by
  have b:=run_sites_band n xs wins len sel i as qs h ip f cap
  have q:=ordinary_band_sum n _ _ b
  have ll:=site_schedule_len n xs wins len i as qs h
  have width:=width_sum n xs wins mass th len ulen win
  have w0:=site_schedule_widths n xs wins len i as qs h
  have w1:(as.map SiteArgs.P).sum≤(siteWidths n xs wins).sum := by
    rw [w0]
    exact sublist_nat_sum ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have p:(as.map SiteArgs.P).sum+(as.map SiteArgs.P).length≤884*n := by
    rw [List.length_map]
    omega
  rw [List.map_map] at q
  have e:=Nat.mul_le_mul_left (18*(n+1)) p
  exact Nat.le_trans q (Nat.le_trans e (by
    rw [show 18*(n+1)*(884*n)=15912*n*(n+1) by
      calc
        _=(18*884)*(n*(n+1)):=by ac_rfl
        _=_:=by simp [Nat.mul_assoc]]
    exact Nat.le_refl _))

#print axioms sublist_nat_sum
#print axioms site_schedule_len
#print axioms site_schedule_widths
#print axioms site_schedule_mass
#print axioms run_sites_length
#print axioms run_sites_rows_bound
#print axioms run_sites_band
#print axioms run_sites_kept_bound

theorem run_sites_kept_from_start (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (sel : SelectorRule) (as : List SiteArgs) (qs : List (List Label))
    (len:wins.length=xs.length) (h:SiteSchedule n xs wins len 0 as qs)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen:xs.length≤n) (win:wins.sum≤6*n)
    (f : List Label) (cap:trimCap n f) :
    ((runSites n xs wins sel 0 as qs f).map (fun e=>e.kept.length)).sum≤15912*n*(n+1)+f.length := by
  cases h with
  | nil=>simp [runSites]
  | @cons i a as q qs hi P good w qc tail =>
    have e:=actual_stage_ok n xs wins 0 hi len f q cap qc a P good sel
    let fs:=keptStage n xs wins 0 f q
    let out:=siteAfter a fs sel
    have a₀:fs.length≤f.length := initial_keep_count n xs wins f q
    have b:=run_sites_kept_bound n xs wins sel 1 as qs len tail mass th ulen win (by omega) (by decide) out e.2
    change (fs.length+((runSites n xs wins sel 1 as qs out).map (fun e=>e.kept.length)).sum)≤_
    omega

def initialAfter (f : List Label) (r H holes tasks : Nat)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule) :=
  if r=0 then f else corridorAfter f r H holes tasks fee pref sel

theorem initial_after_bounds (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (n : Nat) (ne:n=T.vertices.length)
    (r H holes tasks : Nat) (hr:H≤r) (hn:holes≤n) (tn:tasks≤n)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule) (bound:selectorBound sel) :
    let f:=initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel
    trimCap n f ∧ f.length≤60*(n+1)*(n+1) := by
  let f:=wholeFastLabels G s A
  have h:trimCap n f := by rw [ne]; exact first_e_cap G vs va
  have len:f.length≤3*(n+1)*(n+1) := by rw [ne]; exact whole_fast_labels_size G vs va
  have inp:inputCap n n f := ⟨fun v m=>(h v m).1,fun v m=>(h v m).2,fun v m=>Or.inl (h v m).2.1⟩
  unfold initialAfter
  change trimCap n (if r=0 then f else corridorAfter f r H holes tasks fee pref sel) ∧
    (if r=0 then f else corridorAfter f r H holes tasks fee pref sel).length≤_
  split
  · rw [Nat.mul_assoc] at len ⊢
    exact ⟨h,by omega⟩
  · have out:=corridor_after_valid f r H holes tasks n n fee pref sel inp hr tn hn
    have e:=release_curves_facts f r H holes tasks n n fee inp hr hn tn
    have c:curveCap n (releaseCurves f r H holes tasks fee):=fun x m=>⟨(e x m).1,(e x m).2.1⟩
    have group:=actual_group_spec n _ c .release holes tasks r
    have rows:=initial_group_rows n _ group (fun g m=>by
      obtain ⟨rr,rm,rfl⟩:=List.mem_map.mp m
      simp [makeBatchGroup]
      omega)
    have sz:=corridor_after_size f r H holes tasks fee pref sel bound (fun v m=>(h v m).1)
    rw [Nat.mul_assoc] at len rows ⊢
    exact ⟨out.2,by omega⟩

theorem full_charge_actual_stages (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (n : Nat) (ne:n=T.vertices.length)
    (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen:xs.length≤n) (win:wins.sum≤6*n) (pos:∀ u∈xs,1≤u.w)
    (as : List SiteArgs) (qs : List (List Label)) (h:SiteSchedule n xs wins len 0 as qs)
    (r H holes tasks : Nat) (hr:H≤r) (hn:holes≤n) (tn:tasks≤n)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule) (bound:selectorBound sel)
    (cs : List TicketCall) (active : Ticket→Bool)
    (tickets : cs.map TicketCall.ticket=actualPropagateTickets n xs active)
    (co:∀ c∈cs,c.ok n wins) :
    let f:=initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel
    let events:=runSites n xs wins sel 0 as qs f
    let input:=(events.map fun e=>e.kept.length).sum
    let rows:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)≤50000000*(n+3)*(n+3) := by
  let f:=initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel
  have ib:=initial_after_bounds G vs va n ne r H holes tasks hr hn tn fee pref sel bound
  change trimCap n f ∧ f.length≤60*(n+1)*(n+1) at ib
  have i:=run_sites_kept_from_start n xs wins sel as qs len h mass th ulen win f ib.1
  have row:=run_sites_rows_bound n xs wins sel 0 as qs len h mass th ulen win (by omega) f ib.1
  let events:=runSites n xs wins sel 0 as qs f
  have input : (events.map fun e=>e.kept.length).sum≤16000*(n+1)*(n+1) := by
    have q:=Nat.mul_le_mul_left (15912*n) (show n+1≤n+1 by omega)
    have e:=Nat.mul_le_mul_right (n+1) (show n≤n+1 by omega)
    have e':=Nat.mul_le_mul_left 15912 e
    change (events.map fun e=>e.kept.length).sum≤15912*n*(n+1)+f.length at i
    rw [Nat.mul_assoc] at i ib ⊢
    omega
  have rows : (events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)≤31977*(n+1)*(n+1) := by
    change (events.map fun e=>e.groups.rowBill).sum≤31941*n*(n+1) at row
    have e:=Nat.mul_le_mul_right (n+1) (show n≤n+1 by omega)
    have e':=Nat.mul_le_mul_left 31941 e
    simp only [Nat.mul_assoc] at row ⊢
    omega
  have init:(wholeFastLabels G s A).length≤3*(n+1)*(n+1) := by rw [ne]; exact whole_fast_labels_size G vs va
  have ob:=made_ordinary_literal n _ _ _ input rows init
  have nd:(cs.map TicketCall.ticket).Nodup := by rw [tickets]; exact actual_propagate_nodup n xs active
  have sub:∀ c∈cs,c.ticket∈allTickets n xs := by
    intro c cm
    have e:c.ticket∈cs.map TicketCall.ticket:=List.mem_map.mpr ⟨c,cm,rfl⟩
    rw [tickets] at e
    exact ((actual_propagate_iff n xs active c.ticket).mp e).1
  have q:=actual_ticket_calls n xs wins mass th len ulen win cs nd sub co
  exact full_charge_bound G vs ns va ha n ne xs wins mass th ulen pos win len _ ob _ q.2.2 q.1 q.2.1

#print axioms run_sites_kept_from_start
#print axioms initial_after_bounds
#print axioms full_charge_actual_stages

end P2775Temporal.AFBridge