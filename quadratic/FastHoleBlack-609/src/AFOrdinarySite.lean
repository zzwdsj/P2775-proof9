import AFStationGroups
namespace P2775Temporal.AFBridge

open Scan

def corridorD (v : Label) (r : Nat) := min (r:Int) v.v.a
def corridorB (v : Label) (r H : Nat) := v.v.b+r-corridorD v r-H
def corridorA (v : Label) (r H : Nat) := v.v.a-corridorD v r+max 0 (-corridorB v r H)
def corridorC (v : Label) (r H : Nat) := max 0 (corridorB v r H)
def corridorFirst (v : Label) (r H : Nat) : Nat :=
  if r≤7 then r+1 else if corridorA v r H<2 then 0 else (max 0 (3-v.v.l)).toNat

def releaseCurveOne (v : Label) (r H holes tasks : Nat) (fee : Int) : Option CurveRecord :=
  let A:=corridorA v r H
  let C:=corridorC v r H
  let first:=corridorFirst v r H
  if C≤(holes:Int) ∧ A+v.v.l+(first:Int)≤(tasks:Int) ∧ first≤r then
    some ⟨C.toNat,if A<2 then A.toNat else 5+first,A+v.v.l,fee,A⟩
  else none

def releaseCurves (fs : List Label) (r H holes tasks : Nat) (fee : Label→Int) :=
  fs.filterMap fun v=>releaseCurveOne v r H holes tasks (fee v)

theorem corridor_fields (v : Label) (r H : Nat) (valid : Valid v.v) :
    0≤corridorD v r ∧ corridorD v r≤(r:Int) ∧ corridorD v r≤v.v.a ∧
    0≤corridorA v r H ∧ 0≤corridorC v r H := by
  obtain ⟨a,l,b⟩:=valid
  unfold corridorA corridorC corridorD
  have max0:=Int.le_max_left 0 (-corridorB v r H)
  have max1:=Int.le_max_left 0 (corridorB v r H)
  simp only [Int.min_def]
  split <;> omega

theorem corridor_first_bound (v : Label) (r H : Nat) (valid : Valid v.v) :
    corridorFirst v r H≤8 ∧ (corridorFirst v r H≤r→corridorFirst v r H≤3) := by
  have l:=valid.2.1
  unfold corridorFirst
  split
  · omega
  · split
    · omega
    · have e:=Int.max_le.mpr (show 0≤(3:Int) ∧ 3-v.v.l≤3 by omega)
      omega

theorem release_curve_one_facts (v : Label) (r H holes tasks n P : Nat) (fee : Int)
    (valid : Valid v.v) (band:key v.v≤(P:Int) ∨ v.v.b≤(P:Int))
    (hr:H≤r) (hn:holes≤n) (tn:tasks≤n) (c : CurveRecord)
    (out:releaseCurveOne v r H holes tasks fee=some c) :
    c.fixed≤n ∧ c.tag<9 ∧ 0≤c.shift ∧ c.shift≤(n:Int) ∧
      0≤c.priority ∧ c.priority≤c.shift ∧
      (P+r<c.fixed→c.shift+r≤(P:Int)+2*r) := by
  have f:=corridor_fields v r H valid
  have first:=corridor_first_bound v r H valid
  have l:=valid.2.1
  have b:=valid.2.2
  unfold releaseCurveOne at out
  dsimp only at out
  split at out
  · rename_i cond
    have eq:=Option.some.inj out
    rw [←eq]
    dsimp only
    have tag : (if corridorA v r H<2 then (corridorA v r H).toNat else 5+corridorFirst v r H)<9 := by
      split
      · omega
      · have q:=first.2 cond.2.2; omega
    refine ⟨by omega,tag,by omega,by omega, f.2.2.2.1,by omega,?_⟩
    intro high
    have e:=release_curve_shift P v.v.a v.v.l v.v.b r H (corridorD v r)
      (corridorB v r H) (corridorA v r H) (corridorC v r H) (by omega)
      ⟨f.1,f.2.1⟩ (by omega) b (by simpa [key] using band) rfl rfl rfl (by omega)
    exact e
  · contradiction

theorem release_curves_facts (fs : List Label) (r H holes tasks n P : Nat) (fee : Label→Int)
    (all : inputCap n P fs) (hr:H≤r) (hn:holes≤n) (tn:tasks≤n) :
    ∀ c∈releaseCurves fs r H holes tasks fee,
      c.fixed≤n ∧ c.tag<9 ∧ 0≤c.shift ∧ c.shift≤(n:Int) ∧
      0≤c.priority ∧ c.priority≤c.shift ∧
      (P+r<c.fixed→c.shift+r≤(P:Int)+2*r) := by
  intro c m
  obtain ⟨v,vm,e⟩:=List.mem_filterMap.mp m
  exact release_curve_one_facts v r H holes tasks n P (fee v) (all.1 v vm) (all.2.2 v vm) hr hn tn c e

theorem release_curve_count (fs : List Label) (r H holes tasks : Nat) (fee : Label→Int) :
    (releaseCurves fs r H holes tasks fee).length≤fs.length :=
  List.length_filterMap_le _ _

def corridorDirectOne (v : Label) (r H holes tasks : Nat) (fee : Int) : List Label :=
  let A:=corridorA v r H
  let C:=corridorC v r H
  if C≤(holes:Int) then
    (List.range (min (corridorFirst v r H) (r+1))).filterMap fun (y : Nat)=>
      if A+v.v.l+(y:Int)≤(tasks:Int) then some ⟨⟨A,v.v.l+(y:Int),C⟩,fee+(y*(y+1)/2:Nat)⟩ else none
  else []

def corridorDirect (fs : List Label) (r H holes tasks : Nat) (fee : Label→Int) :=
  fs.flatMap fun v=>corridorDirectOne v r H holes tasks (fee v)

theorem corridor_direct_count (fs : List Label) (r H holes tasks : Nat) (fee : Label→Int)
    (all:∀ v∈fs,Valid v.v) : (corridorDirect fs r H holes tasks fee).length≤8*fs.length := by
  unfold corridorDirect
  rw [List.length_flatMap]
  have e:=map_sum_mono fs (fun v=>(corridorDirectOne v r H holes tasks (fee v)).length)
    (fun _=>8) (fun v m=>by
      have first:=(corridor_first_bound v r H (all v m)).1
      unfold corridorDirectOne
      dsimp only
      split
      · have e:=List.length_filterMap_le (fun y:Nat=>if corridorA v r H+v.v.l+y≤(tasks:Int) then
          some (Label.mk ⟨corridorA v r H,v.v.l+y,corridorC v r H⟩ (fee v+(y*(y+1)/2:Nat))) else none)
          (List.range (min (corridorFirst v r H) (r+1)))
        rw [List.length_range] at e
        omega
      · simp)
  rwa [sum_const] at e

theorem corridor_direct_good (v : Label) (r H holes tasks n : Nat) (fee : Int) (valid : Valid v.v)
    (hn:holes≤n) (tn:tasks≤n) (u : Label) (mem : u∈corridorDirectOne v r H holes tasks fee) :
    Valid u.v ∧ key u.v≤(n:Int) ∧ u.v.b≤(n:Int) := by
  have f:=corridor_fields v r H valid
  have l:=valid.2.1
  unfold corridorDirectOne at mem
  dsimp only at mem
  split at mem
  · rename_i hc
    obtain ⟨y,ym,e⟩:=List.mem_filterMap.mp mem
    split at e
    · rename_i tk
      have eq:=Option.some.inj e
      rw [←eq]
      unfold Valid key
      dsimp only
      omega
    · contradiction
  · contradiction

theorem release_send_good (n tasks : Nat) (c : CurveRecord) (x : Int) (pref : Int→Int)
    (cap:c.fixed≤n) (pri:0≤c.priority ∧ c.priority≤c.shift)
    (range:0≤x ∧ x≤(tasks:Int)) (tn:tasks≤n) (feas:0≤x-c.shift) :
    Valid (curveSend .release pref c x).v ∧ key (curveSend .release pref c x).v≤(n:Int) ∧
      (curveSend .release pref c x).v.b≤(n:Int) := by
  unfold Valid key curveSend
  dsimp only
  omega

#print axioms corridor_fields
#print axioms corridor_first_bound
#print axioms release_curve_one_facts
#print axioms release_curves_facts
#print axioms release_curve_count
#print axioms corridor_direct_count
#print axioms corridor_direct_good
#print axioms release_send_good

structure PickedCurve where
  curve : CurveRecord
  row : Int
deriving DecidableEq, Repr

def groupLow (g : BatchGroup) := max g.low (g.firstShift+g.A)
def groupHigh (g : BatchGroup) := min g.high (g.lastShift+g.B)
def groupWidth (g : BatchGroup) := denseWidth g.low g.high g.firstShift g.lastShift g.A g.B

def SelectorRule := CurveRun→BatchGroup→List (Nat×Nat)

def selectorBound (sel : SelectorRule) := ∀ r g,(sel r g).length≤4*groupWidth g

-- The actual send() checks m in [A,B]; index guards in this execution
-- model are redundant once the actual selector's sound index contract is
-- imported. All row/column outputs stay in the true group domain.
def pickOne (r : CurveRun) (g : BatchGroup) (ij : Nat×Nat) : Option PickedCurve :=
  if ij.1<groupWidth g then
    (r.items[ij.2]?).bind fun c=>
      let x:=groupLow g+ij.1
      let m:=x-c.shift
      if g.A≤m ∧ m≤g.B then some ⟨c,x⟩ else none
  else none

def batchPicks (mode : BatchMode) (holes tasks B : Nat) (xs : List CurveRecord) (sel : SelectorRule) :=
  (actualRuns xs).flatMap fun r=>
    let g:=makeBatchGroup mode holes tasks B r
    (sel r g).filterMap (pickOne r g)

theorem pick_one_facts (r : CurveRun) (g : BatchGroup) (ij : Nat×Nat)
    (p : PickedCurve) (h : pickOne r g ij=some p) :
    p.curve∈r.items ∧ g.low≤p.row ∧ p.row≤g.high ∧
      g.A≤p.row-p.curve.shift ∧ p.row-p.curve.shift≤g.B := by
  unfold pickOne at h
  split at h
  · rename_i hi
    cases cm:r.items[ij.2]? with
    | none=>simp [cm] at h
    | some c =>
      simp only [cm] at h
      change (if g.A≤groupLow g+ij.1-c.shift ∧ groupLow g+ij.1-c.shift≤g.B then some ⟨c,groupLow g+ij.1⟩ else none)=some p at h
      split at h
      · rename_i feas
        have eq:=Option.some.inj h
        rw [←eq]
        dsimp only
        have cidx : c∈r.items := by
          obtain ⟨i,e⟩:=List.getElem?_eq_some_iff.mp cm
          exact List.mem_iff_getElem.mpr ⟨_,i,e⟩
        have wl : groupWidth g=(groupHigh g+1-groupLow g).toNat := rfl
        have low:=Int.le_max_left g.low (g.firstShift+g.A)
        have high:=Int.min_le_left g.high (g.lastShift+g.B)
        unfold groupLow groupHigh at wl
        unfold groupLow
        exact ⟨cidx,by omega,by omega,feas.1,feas.2⟩
      · contradiction
  · contradiction

-- Group identity follows from encoded group equality only with the
-- actual category cap. This version is the one used below.
theorem batch_pick_facts (n : Nat) (mode : BatchMode) (holes tasks B : Nat) (xs : List CurveRecord)
    (cap : curveCap n xs) (sel : SelectorRule) (p : PickedCurve)
    (m:p∈batchPicks mode holes tasks B xs sel) :
    ∃ r∈actualRuns xs,
      let g:=makeBatchGroup mode holes tasks B r
      p.curve∈xs ∧ p.curve.fixed=g.fixed ∧ g.low≤p.row ∧ p.row≤g.high ∧
        g.A≤p.row-p.curve.shift ∧ p.row-p.curve.shift≤g.B ∧ p.curve.tag=g.tag := by
  obtain ⟨r,rm,pm⟩:=List.mem_flatMap.mp m
  obtain ⟨ij,im,eq⟩:=List.mem_filterMap.mp pm
  let g:=makeBatchGroup mode holes tasks B r
  have e:=pick_one_facts r g ij p eq
  have src:=run_item_source xs r rm p.curve e.1
  have fs:=run_item_source xs r rm r.first (by simp [CurveRun.items])
  have same: p.curve.code=r.first.code := (actual_runs_exact xs).keys r rm _ e.1
  have a:=cap p.curve src
  have b:=cap r.first fs
  unfold CurveRecord.code at same
  refine ⟨r,rm,src,?_,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,?_⟩
  · change p.curve.fixed=r.first.fixed; omega
  · change p.curve.tag=r.first.tag; omega

theorem batch_pick_count (mode : BatchMode) (holes tasks B : Nat) (xs : List CurveRecord)
    (sel : SelectorRule) (bound : selectorBound sel) :
    (batchPicks mode holes tasks B xs sel).length≤4*denseSum (actualBatchGroups mode holes tasks B xs) := by
  unfold batchPicks
  rw [List.length_flatMap]
  have e:=map_sum_mono (actualRuns xs)
    (fun r=>((sel r (makeBatchGroup mode holes tasks B r)).filterMap (pickOne r (makeBatchGroup mode holes tasks B r))).length)
    (fun r=>4*groupWidth (makeBatchGroup mode holes tasks B r))
    (fun r _=>Nat.le_trans (List.length_filterMap_le _ _) (bound r _))
  rw [map_sum_mul] at e
  unfold denseSum actualBatchGroups
  rw [List.map_map]
  exact e

#print axioms pick_one_facts
#print axioms batch_pick_facts
#print axioms batch_pick_count

theorem debt_source_witness (fs : List Label) (h0 : Int) (J holes tasks : Nat)
    (c : CurveRecord) (m:c∈stationDebtCurves fs h0 J holes tasks) :
    ∃ v∈fs,∃ z y,(z,y)∈stationPairs ∧ stationDebtOne v h0 z y J holes tasks=some c := by
  obtain ⟨v,vm,cm⟩:=List.mem_flatMap.mp m
  obtain ⟨pair,pm,eq⟩:=List.mem_filterMap.mp cm
  exact ⟨v,vm,pair.1,pair.2,pm,eq⟩

theorem extra_source_witness (fs : List Label) (h0 : Int) (J tasks : Nat)
    (c : CurveRecord) (m:c∈stationExtraCurves fs h0 J tasks) :
    ∃ v∈fs,∃ z y,(z,y)∈stationPairs ∧ stationExtraOne v h0 z y J tasks=some c := by
  obtain ⟨v,vm,cm⟩:=List.mem_flatMap.mp m
  obtain ⟨pair,pm,eq⟩:=List.mem_filterMap.mp cm
  exact ⟨v,vm,pair.1,pair.2,pm,eq⟩

theorem debt_input_facts (fs : List Label) (h0 : Int) (J holes tasks n P : Nat)
    (all : inputCap n P fs) (hb : 0≤h0 ∧ h0≤1) (tn:tasks≤n) :
    ∀ c∈stationDebtCurves fs h0 J holes tasks,
      c.fixed≤n ∧ c.tag<9 ∧ -(n:Int)-2≤c.shift ∧ c.shift≤0 ∧
      (P+2<c.fixed→-(P:Int)-2≤c.shift) ∧ 0≤c.priority ∧ c.priority≤(c.fixed:Int) := by
  intro c m
  obtain ⟨v,vm,z,y,pm,e⟩:=debt_source_witness fs h0 J holes tasks c m
  obtain ⟨a,b,c',d,f⟩:=station_debt_one_facts v h0 z y J holes tasks n P (all.1 v vm)
    (all.2.1 v vm).2 (all.2.1 v vm).1 (all.2.2 v vm) hb pm tn c e
  exact ⟨a,b,c',d,f,station_debt_priority v h0 z y J holes tasks (all.1 v vm) hb pm c e⟩

theorem extra_input_facts (fs : List Label) (h0 : Int) (J tasks n P : Nat)
    (all : inputCap n P fs) (hb : 0≤h0 ∧ h0≤1) (tn:tasks≤n) :
    ∀ c∈stationExtraCurves fs h0 J tasks,
      c.fixed≤n ∧ c.tag<9 ∧ -(n:Int)-3≤c.shift ∧ c.shift≤(c.fixed:Int)+1 ∧
      c.priority≤0 ∧ -c.priority≤(c.fixed:Int) := by
  intro c m
  obtain ⟨v,vm,z,y,pm,e⟩:=extra_source_witness fs h0 J tasks c m
  obtain ⟨a,b,c',d⟩:=station_extra_one_facts v h0 z y J tasks n (all.1 v vm)
    (all.2.1 v vm).2 (all.2.1 v vm).1 hb pm tn c e
  exact ⟨a,b,c',d,station_extra_priority v h0 z y J tasks (all.1 v vm) hb pm c e⟩

def batchLabels (mode : BatchMode) (holes tasks B : Nat) (xs : List CurveRecord)
    (sel : SelectorRule) (pref : Int→Int) :=
  (batchPicks mode holes tasks B xs sel).map fun p=>curveSend mode pref p.curve p.row

def stationRaw (fs : List Label) (h0 : Int) (J holes tasks : Nat)
    (pref : Int→Int) (sel : SelectorRule) :=
  stationDirectLabels fs h0 J holes tasks pref++
    batchLabels .debt holes tasks J (stationDebtCurves fs h0 J holes tasks) sel pref++
    batchLabels .extra holes tasks J (stationExtraCurves fs h0 J tasks) sel pref

def stationAfter (fs : List Label) (h0 : Int) (J holes tasks : Nat)
    (pref : Int→Int) (sel : SelectorRule) :=
  compress (stationRaw fs h0 J holes tasks pref sel)

theorem station_raw_good (fs : List Label) (h0 : Int) (J holes tasks n P : Nat)
    (pref : Int→Int) (sel : SelectorRule)
    (all : inputCap n P fs) (hb : 0≤h0 ∧ h0≤1) (tn:tasks≤n) (hn:holes≤n) :
    ∀ u∈stationRaw fs h0 J holes tasks pref sel,outputGood n (P+J+3) u := by
  have debt:=debt_input_facts fs h0 J holes tasks n P all hb tn
  have extra:=extra_input_facts fs h0 J tasks n P all hb tn
  have dc:curveCap n (stationDebtCurves fs h0 J holes tasks):=fun c m=>⟨(debt c m).1,(debt c m).2.1⟩
  have ec:curveCap n (stationExtraCurves fs h0 J tasks):=fun c m=>⟨(extra c m).1,(extra c m).2.1⟩
  intro u um
  unfold stationRaw at um
  simp only [List.mem_append] at um
  rcases um with (dm|dm)|em
  · exact station_direct_good fs h0 J holes tasks n P pref all hb tn hn u dm
  · obtain ⟨p,pm,rfl⟩:=List.mem_map.mp dm
    obtain ⟨r,rm,src,eq,lo,hi,feas,feas',ta⟩:=batch_pick_facts n .debt holes tasks J _ dc sel p pm
    have v:=debt p.curve src
    exact debt_send_good n P J holes p.curve p.row pref v.1 v.2.2.2.2.2 v.2.2.2.2.1
      ⟨lo,hi⟩ hn feas
  · obtain ⟨p,pm,rfl⟩:=List.mem_map.mp em
    obtain ⟨r,rm,src,eq,lo,hi,feas,feas',ta⟩:=batch_pick_facts n .extra holes tasks J _ ec sel p pm
    have v:=extra p.curve src
    have l:(p.curve.fixed:Int)+2≤p.row := by
      dsimp [makeBatchGroup] at eq lo
      rw [eq]
      exact lo
    exact extra_send_good n P J tasks p.curve p.row pref v.2.2.2.2 ⟨l,hi⟩ tn

theorem station_after_cap (fs : List Label) (h0 : Int) (J holes tasks n P : Nat)
    (pref : Int→Int) (sel : SelectorRule)
    (all : inputCap n P fs) (hb : 0≤h0 ∧ h0≤1) (tn:tasks≤n) (hn:holes≤n) :
    statesBound n (P+J+3) (stationAfter fs h0 J holes tasks pref sel) := by
  have h:=station_raw_good fs h0 J holes tasks n P pref sel all hb tn hn
  refine ⟨compress_unique _,?_,?_,?_⟩
  · intro u m; exact (h u (compress_sound m)).1
  · intro u m; have q:=h u (compress_sound m); exact ⟨q.2.1,q.2.2.1⟩
  · intro u m; exact (h u (compress_sound m)).2.2.2

theorem insert_length_bound (v : Label) (xs : List Label) :
    (insert v xs).length≤xs.length+1 := by
  induction xs with
  | nil=>simp [insert]
  | cons a xs ih=>
    unfold insert
    split
    · split <;> simp
    · simp; omega

theorem compress_length_bound (xs : List Label) : (compress xs).length≤xs.length := by
  have e (ys acc : List Label) :
      (ys.foldl (fun acc x=>insert x acc) acc).length≤ys.length+acc.length := by
    induction ys generalizing acc with
    | nil=>simp
    | cons x xs ih=>
      rw [List.foldl_cons,List.length_cons]
      have q:=ih (insert x acc)
      have z:=insert_length_bound x acc
      omega
  simpa [compress] using e xs []

theorem station_after_size (fs : List Label) (h0 : Int) (J holes tasks : Nat)
    (pref : Int→Int) (sel : SelectorRule) (bound : selectorBound sel) :
    (stationAfter fs h0 J holes tasks pref sel).length≤40*fs.length+
      4*(denseSum (actualBatchGroups .debt holes tasks J (stationDebtCurves fs h0 J holes tasks))+
         denseSum (actualBatchGroups .extra holes tasks J (stationExtraCurves fs h0 J tasks))) := by
  have d:=station_direct_count fs h0 J holes tasks pref
  have a:=batch_pick_count .debt holes tasks J (stationDebtCurves fs h0 J holes tasks) sel bound
  have b:=batch_pick_count .extra holes tasks J (stationExtraCurves fs h0 J tasks) sel bound
  have e:=compress_length_bound (stationRaw fs h0 J holes tasks pref sel)
  unfold stationRaw batchLabels at e
  simp only [List.length_append,List.length_map] at e
  unfold stationAfter stationRaw batchLabels
  omega

def corridorRaw (fs : List Label) (r H holes tasks : Nat) (fee : Label→Int)
    (pref : Int→Int) (sel : SelectorRule) :=
  corridorDirect fs r H holes tasks fee++
    batchLabels .release holes tasks r (releaseCurves fs r H holes tasks fee) sel pref

def corridorAfter (fs : List Label) (r H holes tasks : Nat) (fee : Label→Int)
    (pref : Int→Int) (sel : SelectorRule) :=
  compress (corridorRaw fs r H holes tasks fee pref sel)

theorem corridor_raw_valid (fs : List Label) (r H holes tasks n P : Nat)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule)
    (all : inputCap n P fs) (hr:H≤r) (tn:tasks≤n) (hn:holes≤n) :
    ∀ u∈corridorRaw fs r H holes tasks fee pref sel,
      Valid u.v ∧ key u.v≤(n:Int) ∧ u.v.b≤(n:Int) := by
  have facts:=release_curves_facts fs r H holes tasks n P fee all hr hn tn
  have cap:curveCap n (releaseCurves fs r H holes tasks fee) :=
    fun c m=>⟨(facts c m).1,(facts c m).2.1⟩
  intro u um
  rcases List.mem_append.mp um with m|m
  · obtain ⟨v,vm,im⟩:=List.mem_flatMap.mp m
    exact corridor_direct_good v r H holes tasks n (fee v) (all.1 v vm) hn tn u im
  · obtain ⟨p,pm,rfl⟩:=List.mem_map.mp m
    obtain ⟨g,gm,src,eq,lo,hi,feas,feas',ta⟩:=batch_pick_facts n .release holes tasks r _ cap sel p pm
    have f:=facts p.curve src
    have v:=release_send_good n tasks p.curve p.row pref f.1 ⟨f.2.2.2.2.1,f.2.2.2.2.2.1⟩
      ⟨lo,hi⟩ tn (by
        have le:=Int.le_max_left 0 ((g.first.tag:Int)-5)
        dsimp [makeBatchGroup] at feas
        omega)
    exact v

theorem corridor_after_valid (fs : List Label) (r H holes tasks n P : Nat)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule)
    (all : inputCap n P fs) (hr:H≤r) (tn:tasks≤n) (hn:holes≤n) :
    DistinctKeys (corridorAfter fs r H holes tasks fee pref sel) ∧
    ∀ u∈corridorAfter fs r H holes tasks fee pref sel,
      Valid u.v ∧ key u.v≤(n:Int) ∧ u.v.b≤(n:Int) :=
  ⟨compress_unique _,fun u m=>corridor_raw_valid fs r H holes tasks n P fee pref sel all hr tn hn u (compress_sound m)⟩

theorem corridor_after_size (fs : List Label) (r H holes tasks : Nat)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule)
    (bound : selectorBound sel) (valid:∀ v∈fs,Valid v.v) :
    (corridorAfter fs r H holes tasks fee pref sel).length≤8*fs.length+
      4*denseSum (actualBatchGroups .release holes tasks r (releaseCurves fs r H holes tasks fee)) := by
  have a:=corridor_direct_count fs r H holes tasks fee valid
  have b:=batch_pick_count .release holes tasks r (releaseCurves fs r H holes tasks fee) sel bound
  have e:=compress_length_bound (corridorRaw fs r H holes tasks fee pref sel)
  unfold corridorRaw batchLabels at e
  simp only [List.length_append,List.length_map] at e
  unfold corridorAfter corridorRaw batchLabels
  omega

#print axioms debt_input_facts
#print axioms extra_input_facts
#print axioms station_raw_good
#print axioms station_after_cap
#print axioms insert_length_bound
#print axioms compress_length_bound
#print axioms station_after_size
#print axioms corridor_raw_valid
#print axioms corridor_after_valid
#print axioms corridor_after_size

structure SiteArgs where
  P : Nat
  J : Nat
  r : Nat
  H : Nat
  h0 : Int
  midHoles : Nat
  midTasks : Nat
  endHoles : Nat
  endTasks : Nat
  pref : Int→Int
  fee : Label→Int
  tri : Int→Int

def SiteArgs.good (n : Nat) (a : SiteArgs) :=
  0≤a.h0 ∧ a.h0≤1 ∧ a.H≤a.r ∧
  a.midHoles≤n ∧ a.midTasks≤n ∧ a.endHoles≤n ∧ a.endTasks≤n

def siteStation (a : SiteArgs) (fs : List Label) (sel : SelectorRule) :=
  stationAfter fs a.h0 a.J a.midHoles a.midTasks a.pref sel

def siteDebt (a : SiteArgs) (fs : List Label) :=
  stationDebtCurves fs a.h0 a.J a.midHoles a.midTasks
def siteExtra (a : SiteArgs) (fs : List Label) :=
  stationExtraCurves fs a.h0 a.J a.midTasks
def siteRelease (a : SiteArgs) (fs : List Label) (sel : SelectorRule) :=
  if a.r=0 then [] else releaseCurves (siteStation a fs sel) a.r a.H a.endHoles a.endTasks a.fee

def siteGroups (a : SiteArgs) (fs : List Label) (sel : SelectorRule) : OrdinaryGroups :=
  ⟨a.P,a.J,a.r,
   actualBatchGroups .debt a.midHoles a.midTasks a.J (siteDebt a fs),
   actualBatchGroups .extra a.midHoles a.midTasks a.J (siteExtra a fs),
   actualBatchGroups .release a.endHoles a.endTasks a.r (siteRelease a fs sel)⟩

def siteAfter (a : SiteArgs) (fs : List Label) (sel : SelectorRule) :=
  if a.r=0 then siteStation a fs sel else
    corridorAfter (siteStation a fs sel) a.r a.H a.endHoles a.endTasks a.fee a.tri sel

theorem site_station_good (n : Nat) (a : SiteArgs) (fs : List Label) (sel : SelectorRule)
    (ag:a.good n) (all:inputCap n a.P fs) :
    statesBound n (a.P+a.J+3) (siteStation a fs sel) :=
  station_after_cap fs a.h0 a.J a.midHoles a.midTasks n a.P a.pref sel all ⟨ag.1,ag.2.1⟩ ag.2.2.2.2.1 ag.2.2.2.1

theorem site_release_facts (n : Nat) (a : SiteArgs) (fs : List Label) (sel : SelectorRule)
    (ag:a.good n) (all:inputCap n a.P fs) :
    ∀ c∈siteRelease a fs sel,
      c.fixed≤n ∧ c.tag<9 ∧ 0≤c.shift ∧ c.shift≤(n:Int) ∧
      0≤c.priority ∧ c.priority≤c.shift ∧
      (a.P+a.J+3+a.r<c.fixed→c.shift+a.r≤(a.P+a.J+3:Int)+2*a.r) := by
  have st:=site_station_good n a fs sel ag all
  intro c m
  unfold siteRelease at m
  split at m
  · contradiction
  · exact release_curves_facts (siteStation a fs sel) a.r a.H a.endHoles a.endTasks n (a.P+a.J+3) a.fee
      st.2 ag.2.2.1 ag.2.2.2.2.2.1 ag.2.2.2.2.2.2 c m

theorem site_groups_ok (n : Nat) (a : SiteArgs) (fs : List Label) (sel : SelectorRule)
    (ag:a.good n) (all:inputCap n a.P fs) :
    (siteGroups a fs sel).ok n := by
  have d:=debt_input_facts fs a.h0 a.J a.midHoles a.midTasks n a.P all ⟨ag.1,ag.2.1⟩ ag.2.2.2.2.1
  have e:=extra_input_facts fs a.h0 a.J a.midTasks n a.P all ⟨ag.1,ag.2.1⟩ ag.2.2.2.2.1
  have r:=site_release_facts n a fs sel ag all
  have dc:curveCap n (siteDebt a fs) := fun c m=>⟨(d c m).1,(d c m).2.1⟩
  have ec:curveCap n (siteExtra a fs) := fun c m=>⟨(e c m).1,(e c m).2.1⟩
  have rc:curveCap n (siteRelease a fs sel) := fun c m=>⟨(r c m).1,(r c m).2.1⟩
  unfold siteGroups OrdinaryGroups.ok
  dsimp only
  refine ⟨actual_group_spec n _ dc _ _ _ _,actual_group_spec n _ ec _ _ _ _,
    actual_group_spec n _ rc _ _ _ _,actual_debt_groups n a.P a.midHoles a.midTasks a.J _ dc ag.2.2.2.1
      (fun c cm=>(d c cm).2.2.2.2.1),
    actual_extra_groups n a.J a.midHoles a.midTasks _ ec (fun c cm=>(e c cm).2.2.2.1),
    actual_release_groups n (a.P+a.J+3) a.r a.endHoles a.endTasks _ rc ag.2.2.2.2.2.2 ?_⟩
  intro c cm h
  have e:=(r c cm).2.2.2.2.2.2 h
  omega

theorem site_after_good (n : Nat) (a : SiteArgs) (fs : List Label) (sel : SelectorRule)
    (ag:a.good n) (all:inputCap n a.P fs) :
    DistinctKeys (siteAfter a fs sel) ∧
      ∀ u∈siteAfter a fs sel,Valid u.v ∧ key u.v≤(n:Int) ∧ u.v.b≤(n:Int) := by
  have st:=site_station_good n a fs sel ag all
  unfold siteAfter
  split
  · exact ⟨st.1,fun u m=>⟨st.2.1 u m,(st.2.2.1 u m).1,(st.2.2.1 u m).2⟩⟩
  · exact corridor_after_valid (siteStation a fs sel) a.r a.H a.endHoles a.endTasks n (a.P+a.J+3)
      a.fee a.tri sel st.2 ag.2.2.1 ag.2.2.2.2.2.2 ag.2.2.2.2.2.1

theorem site_columns_count (a : SiteArgs) (fs : List Label) (sel : SelectorRule) :
    (siteDebt a fs).length+(siteExtra a fs).length+(siteRelease a fs sel).length≤
      10*fs.length+(siteStation a fs sel).length := by
  have d:=station_curve_count fs a.h0 a.J a.midHoles a.midTasks
  change (siteDebt a fs).length+(siteExtra a fs).length≤_ at d
  have e : (siteRelease a fs sel).length≤(siteStation a fs sel).length := by
    unfold siteRelease
    split
    · simp
    · exact release_curve_count _ _ _ _ _ _
  omega

theorem site_chain_input_bound (a : SiteArgs) (fs : List Label) (sel : SelectorRule)
    (bound:selectorBound sel) :
    (siteStation a fs sel).length≤40*fs.length+4*(siteGroups a fs sel).rowBill := by
  have e:=station_after_size fs a.h0 a.J a.midHoles a.midTasks a.pref sel bound
  change (siteStation a fs sel).length≤_ at e
  unfold siteGroups OrdinaryGroups.rowBill
  dsimp only
  unfold siteDebt siteExtra
  omega

def radixWorkActual {α : Type} [DecidableEq α] (g s : α→Int) (xs : List α) :=
  if xs=[] then 0 else
    let a:=actualBounds s xs
    let ys:=radixActual s xs
    let b:=actualBounds g ys
    radixBill xs.length (a.2-a.1+1).toNat+radixBill ys.length (b.2-b.1+1).toNat

theorem radix_work_curves (n : Nat) (xs : List CurveRecord)
    (caps : curveCap n xs)
    (span:∀ c∈xs,-(n:Int)-3≤c.shift ∧ c.shift≤(n:Int)+1) :
    radixWorkActual CurveRecord.code CurveRecord.shift xs≤10*xs.length+32*(n+1) := by
  unfold radixWorkActual
  split
  · omega
  · rename_i ne
    let ys:=radixActual CurveRecord.shift xs
    have len:(ys.length)=xs.length := by dsimp [ys]; rw [radix_actual_exact,stable_radix_length]
    have non:ys≠[] := by intro e; simp [e] at len; exact ne (by simpa using len.symm)
    have h:=radix_actual_width CurveRecord.shift xs ne (-(n:Int)-3) ((n:Int)+1) (fun c m=>span c m)
    have g:=radix_actual_width CurveRecord.code ys non 0 (9*(n:Int)+8)
      (fun c m=>by
        have cm:c∈xs := by
          apply (stable_radix_member CurveRecord.shift xs c).mp
          simpa [ys,radix_actual_exact] using m
        have e:=caps c cm
        unfold CurveRecord.code
        omega)
    change radixBill xs.length ((actualBounds CurveRecord.shift xs).2-(actualBounds CurveRecord.shift xs).1+1).toNat+
      radixBill ys.length ((actualBounds CurveRecord.code ys).2-(actualBounds CurveRecord.code ys).1+1).toNat≤_
    rw [len]
    exact radix_two_bill n xs.length _ _ (by omega) (by omega)

theorem site_radix_count (n : Nat) (a : SiteArgs) (fs : List Label) (sel : SelectorRule)
    (ag:a.good n) (all:inputCap n a.P fs) :
    radixWorkActual CurveRecord.code CurveRecord.shift (siteDebt a fs)+
      radixWorkActual CurveRecord.code CurveRecord.shift (siteExtra a fs)+
      radixWorkActual CurveRecord.code CurveRecord.shift (siteRelease a fs sel)
      ≤10*((siteDebt a fs).length+(siteExtra a fs).length+(siteRelease a fs sel).length)+96*(n+1) := by
  have d:=debt_input_facts fs a.h0 a.J a.midHoles a.midTasks n a.P all ⟨ag.1,ag.2.1⟩ ag.2.2.2.2.1
  have e:=extra_input_facts fs a.h0 a.J a.midTasks n a.P all ⟨ag.1,ag.2.1⟩ ag.2.2.2.2.1
  have r:=site_release_facts n a fs sel ag all
  have dc:curveCap n (siteDebt a fs) := fun c m=>⟨(d c m).1,(d c m).2.1⟩
  have ec:curveCap n (siteExtra a fs) := fun c m=>⟨(e c m).1,(e c m).2.1⟩
  have rc:curveCap n (siteRelease a fs sel) := fun c m=>⟨(r c m).1,(r c m).2.1⟩
  have x:=radix_work_curves n _ dc (fun c m=>by have z:=d c m; omega)
  have y:=radix_work_curves n _ ec (fun c m=>by have z:=e c m; omega)
  have z:=radix_work_curves n _ rc (fun c m=>by have z:=r c m; omega)
  omega

#print axioms site_station_good
#print axioms site_release_facts
#print axioms site_groups_ok
#print axioms site_after_good
#print axioms site_columns_count
#print axioms site_chain_input_bound
#print axioms radix_work_curves
#print axioms site_radix_count

end P2775Temporal.AFBridge