import AFParkingRun
namespace P2775Temporal.AFBridge

theorem unit_gap_sum (us : List SchedUnit) (gaps : List Nat) (h : unitGapShape us gaps) :
    gaps.sum≤(us.map SchedUnit.w).sum := by
  induction us generalizing gaps with
  | nil =>
    have e:=h.1
    simp at e
    simp [e]
  | cons u us ih =>
    cases gaps with
    | nil => have e:=h.1; simp at e
    | cons d ds =>
      have d:=h.2 0 d u (by simp) (by simp)
      have tail : unitGapShape us ds := by
        refine ⟨by have e:=h.1; simpa using e,?_⟩
        intro j d u hd hu
        exact h.2 (j+1) d u (by simpa using hd) (by simpa using hu)
      have e:=ih ds tail
      simp only [List.sum_cons,List.map_cons]
      omega

theorem block_gap_sum (K B : Nat) (xs : List SchedUnit)
    (kb : K≤B) (b : SchedBlock) (m : b∈(scheduleRun K B xs).blocks)
    (gaps : List Nat) (h : unitGapShape (blockUnits xs b) gaps) : gaps.sum≤b.weight := by
  have q:=unit_gap_sum _ _ h
  unfold blockUnits at q
  rw [List.map_drop,List.map_take] at q
  have p:=partition_bounds (schedule_partition kb xs).1 b m
  rw [slice_sum _ _ _ (by omega)] at q
  have r:=((exact_schedule K B xs).2.2.2 b m).2.2
  rwa [←r] at q

theorem cuts_bound (p : Nat) (gaps : List Nat) : ∀ x∈cutsFrom p gaps,x≤p+gaps.sum := by
  induction gaps generalizing p with
  | nil=>simp [cutsFrom]
  | cons d ds ih=>
    intro x m
    rw [cutsFrom] at m
    rcases List.mem_cons.mp m with rfl|m
    · simp
    · have e:=ih (p+d) x m
      simpa [Nat.add_assoc] using e

theorem cuts_length (p : Nat) (gaps : List Nat) : (cutsFrom p gaps).length=gaps.length+1 := by
  rw [cuts_stations,List.length_append,stations_length]
  rfl

def parkingProxy (k D R seqCells needPops : Nat) :=
  k+2*D+2*(R+1)+seqCells+needPops

theorem parking_proxy_bound (k D R seqCells needPops : Nat)
    (rh:R≤D) (s:seqCells≤2*k+2*D) (q:needPops≤seqCells) :
    parkingProxy k D R seqCells needPops≤10*(k+D+1) := by
  unfold parkingProxy
  omega

theorem all_parking_proxy_bound (n : Nat) (xs : List SchedUnit)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n) :
    ((scaleList n).map fun K=>spanWidth n K*((scheduleRun K (budget n K) xs).blocks.map
      (fun b=>10*(n+b.weight+1))).sum).sum≤7600*n*(n+1) := by
  have e : ∀ K∈scaleList n,
      spanWidth n K*((scheduleRun K (budget n K) xs).blocks.map (fun b=>10*(n+b.weight+1))).sum
      ≤10*(n+1)*scheduledAt n K xs+20*n*K := by
    intro K mem
    let bs:=(scheduleRun K (budget n K) xs).blocks
    have kb:K≤budget n K := (budget_spec n K ((scale_props n).1 K mem).2 ((scale_props n).1 K mem).1).2.1
    have sw:=span_width_bound n K ((scale_props n).1 K mem).1
    have sum_eq : (bs.map (fun b=>10*(n+b.weight+1))).sum =
        10*((n+1)*bs.length+(bs.map SchedBlock.weight).sum) := by
      rw [map_sum_mul]
      have q : bs.map (fun b=>n+b.weight+1)=bs.map (fun b=>n+1+b.weight) := by
        apply List.map_congr_left; intro b _; omega
      rw [q,map_sum_add]
      have const_sum (a : Nat) (ys : List SchedBlock) : (ys.map (fun _=>a)).sum=a*ys.length := by
        induction ys with
        | nil=>simp
        | cons x xs ih=>simp [ih,Nat.mul_add]; omega
      rw [const_sum]
    change spanWidth n K*(bs.map (fun b=>10*(n+b.weight+1))).sum≤10*(n+1)*(2*K*bs.length)+20*n*K
    rw [sum_eq,(schedule_partition kb xs).2.1]
    have q:=Nat.mul_le_mul_left 10 (Nat.add_le_add_left mass ((n+1)*bs.length))
    have a:=Nat.mul_le_mul sw q
    have r : 2*K*(10*((n+1)*bs.length+n))=10*(n+1)*(2*K*bs.length)+20*n*K := by
      rw [Nat.mul_add,Nat.mul_add]
      have x : 2*K*(10*((n+1)*bs.length))=10*(n+1)*(2*K*bs.length) := by ac_rfl
      have y : 2*K*(10*n)=20*n*K := by
        calc
          _=(2*10)*(n*K):=by ac_rfl
          _=_:=by simp [Nat.mul_assoc]
      rw [x,y]
    exact Nat.le_trans a (by rw [r]; exact Nat.le_refl _)
  have h:=map_sum_mono (scaleList n) _ _ e
  rw [map_sum_add,map_sum_mul,map_sum_mul,List.map_id'] at h
  have a:=Nat.mul_le_mul_left (10*(n+1)) (scheduled_total n xs mass th)
  have b:=Nat.mul_le_mul_left (20*n) (scale_sum n)
  have a' : 10*(n+1)*((scaleList n).map (fun K=>scheduledAt n K xs)).sum≤7560*(n*(n+1)) := by
    calc
      _≤10*(n+1)*(756*n):=a
      _=(10*756)*(n*(n+1)):=by ac_rfl
      _=_:=rfl
  have b' : 20*n*(scaleList n).sum≤40*(n*(n+1)) := by
    have q:=Nat.mul_le_mul_left (40*n) (show n≤n+1 by omega)
    have z : 20*n*(2*n)=40*n*n := by
      calc
        _=(20*2)*(n*n):=by ac_rfl
        _=_:=by simp [Nat.mul_assoc]
    rw [z] at b
    rw [←Nat.mul_assoc]
    exact Nat.le_trans b q
  rw [Nat.mul_assoc]
  omega

#print axioms unit_gap_sum
#print axioms block_gap_sum
#print axioms cuts_bound
#print axioms cuts_length
#print axioms parking_proxy_bound
#print axioms all_parking_proxy_bound

theorem sum_positive_length (xs : List Nat) (h : ∀ x∈xs,1≤x) : xs.length≤xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have e:=ih (fun y m=>h y (by simp [m]))
    have z:=h x (by simp)
    simp only [List.length_cons,List.sum_cons]
    omega

theorem block_parking_constructor_bill (n K B k : Nat) (xs : List SchedUnit)
    (actual : xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (kn : K≤n) (kk : K≤k) (kb : K≤B) (b : SchedBlock)
    (m : b∈(scheduleRun K B xs).blocks) (notSingle : b.first+1<b.last)
    (gaps : List Nat) (shape : unitGapShape (blockUnits xs b) gaps) :
    ∃ final,
      let D:=gaps.sum
      let sts:=stationsFrom 0 gaps
      let cuts:=cutsFrom 0 gaps
      let arr:=sweepLast 0 D 0 sts.tail
      let cells:=((List.range' 2 (k-2)).map fun a=>(parkRow k D final sts a).length).sum
      let sq:=parkRow k D final sts (k-1)
      let need:=fillNeed k cuts.tail ⟨k-1,0,sq⟩
      arr.length=D ∧ (∀ j<D,arr[j]?=some (predecessor j sts)) ∧
      (0::need.1).length=cuts.length ∧
      parkingProxy k D gaps.length cells need.2.q≤10*(k+b.weight+1) := by
  have light:=block_gaps_light n K B k xs actual kn kk b m notSingle gaps shape
  have p:=partition_bounds (schedule_partition kb xs).1 b m
  have len : (blockUnits xs b).length=b.last-b.first := by simp [blockUnits,List.length_take,Nat.min_eq_left p.2]
  have ne : gaps≠[] := by
    intro e
    have q:=shape.1
    rw [len,e] at q
    simp at q
    omega
  let D:=gaps.sum
  let sts:=stationsFrom 0 gaps
  let cuts:=cutsFrom 0 gaps
  obtain ⟨f,last,g,cell⟩:=block_parking_geometry n K B k xs actual kn kk kb b m notSingle gaps shape
  have sweep:=last_array_exact gaps ne (fun d dm=>(light d dm).1)
  have coverage:=final_station_gap k 0 gaps ne (fun d dm=>(light d dm).1) (fun d dm=>(light d dm).2) f last
  have dcap:=g.finalD
  have reach : D≤f+k-1 := by omega
  have targets : ∀ c∈cuts.tail,c≤D := by
    intro c cm
    have h:=cuts_bound 0 gaps c (List.mem_of_mem_tail cm)
    simpa [D] using h
  let sq:=parkRow k D f sts (k-1)
  let need:=fillNeed k cuts.tail ⟨k-1,0,sq⟩
  have needBound:=need_constructor_bound k D f sts cuts.tail g targets reach
  change need.1.length=cuts.tail.length ∧ need.2.q≤sq.length at needBound
  let cells:=((List.range' 2 (k-2)).map fun a=>(parkRow k D f sts a).length).sum
  have km : k-1∈List.range' 2 (k-2) := by
    apply List.mem_range'.mpr
    have k8:=g.k8
    exact ⟨k-3,by omega,by simp; omega⟩
  have sqBound : sq.length≤cells := map_sum_ge_member (List.range' 2 (k-2))
    (fun a=>(parkRow k D f sts a).length) (k-1) km
  have seqBound:cells≤2*k+2*D := cell
  have rn:=sum_positive_length gaps (fun d dm=>(light d dm).1)
  have bill:=parking_proxy_bound k D gaps.length cells need.2.q rn seqBound (by omega)
  have w:=block_gap_sum K B xs kb b m gaps shape
  refine ⟨f,sweep.1,sweep.2,?_,?_⟩
  · change (0::need.1).length=cuts.length
    rw [List.length_cons,needBound.1,List.length_tail]
    have cutlen : cuts.length=gaps.length+1 := cuts_length 0 gaps
    omega
  · change parkingProxy k D gaps.length cells need.2.q≤10*(k+b.weight+1)
    change D≤b.weight at w
    omega

#print axioms sum_positive_length
#print axioms block_parking_constructor_bill

-- AF.cpp batch lines 495-505: L=max(low,first.shift+A),
-- R=min(high,last.shift+B). Width is zero if L>R.
def denseWidth (low high firstShift lastShift A B : Int) : Nat :=
  (min high (lastShift+B)+1-max low (firstShift+A)).toNat

theorem dense_width_box (n : Nat) (low high firstShift lastShift A B : Int)
    (span : high-low≤(n : Int)) :
    denseWidth low high firstShift lastShift A B≤n+1 := by
  unfold denseWidth
  have e:=Int.min_le_left high (lastShift+B)
  have f:=Int.le_max_left low (firstShift+A)
  have q:=Int.toNat_le_toNat (show min high (lastShift+B)+1-max low (firstShift+A)≤(n : Int)+1 by omega)
  simpa using q

theorem debt_dense_width (n P : Nat) (low high firstShift lastShift A B : Int)
    (hc : high≤0) (ha : 1≤A) (r : -(P : Int)-2≤firstShift) :
    denseWidth low high firstShift lastShift A B≤P+3 := by
  unfold denseWidth
  have e:=Int.min_le_left high (lastShift+B)
  have f:=Int.le_max_right low (firstShift+A)
  have q:=Int.toNat_le_toNat (show min high (lastShift+B)+1-max low (firstShift+A)≤(P : Int)+3 by omega)
  simpa using q

theorem surplus_dense_width (J k : Nat) (low high firstShift lastShift A : Int)
    (l : (k : Int)+2≤low) (h : lastShift≤(k : Int)+1) :
    denseWidth low high firstShift lastShift A J≤J := by
  unfold denseWidth
  have e:=Int.min_le_right high (lastShift+J)
  have f:=Int.le_max_left low (firstShift+A)
  have q:=Int.toNat_le_toNat (show min high (lastShift+J)+1-max low (firstShift+A)≤(J : Int) by omega)
  simpa using q

theorem release_dense_width (P r : Nat) (low high firstShift lastShift A : Int)
    (l : 0≤low) (h : lastShift+r≤(P : Int)+2*r) :
    denseWidth low high firstShift lastShift A r≤P+2*r+1 := by
  unfold denseWidth
  have e:=Int.min_le_right high (lastShift+r)
  have f:=Int.le_max_left low (firstShift+A)
  have q:=Int.toNat_le_toNat (show min high (lastShift+r)+1-max low (firstShift+A)≤(P : Int)+2*r+1 by omega)
  simpa using q

-- Literal fixed group order and 9-way category encoding are injective.
theorem encoded_group_inj (f1 f2 t1 t2 : Nat) (a:t1<9) (b:t2<9)
    (h:9*f1+t1=9*f2+t2) : f1=f2 ∧ t1=t2 := by omega

structure BatchGroup where
  fixed : Nat
  tag : Nat
  low : Int
  high : Int
  firstShift : Int
  lastShift : Int
  A : Int
  B : Int
deriving DecidableEq, Repr

def BatchGroup.asDense (g : BatchGroup) : DenseGroup :=
  ⟨g.fixed,g.tag,denseWidth g.low g.high g.firstShift g.lastShift g.A g.B⟩

def BatchGroup.code (g : BatchGroup) := 9*g.fixed+g.tag

def denseSum (xs : List BatchGroup) := (xs.map fun g=>g.asDense.width).sum

def GroupSpec (n : Nat) (xs : List BatchGroup) : Prop :=
  xs.Pairwise (fun a b=>a.code<b.code) ∧ ∀ g∈xs,g.fixed≤n ∧ g.tag<9

theorem dense_group_spec (n : Nat) (xs : List BatchGroup) (g : GroupSpec n xs) :
    ((xs.map BatchGroup.asDense).Pairwise fun a b=>denseKey a≠denseKey b) ∧
      ∀ a∈xs.map BatchGroup.asDense,a.fixed≤n ∧ a.tag<9 := by
  obtain ⟨order,cap⟩:=g
  constructor
  · induction xs with
    | nil=>simp
    | cons a xs ih =>
      obtain ⟨head,tail⟩:=List.pairwise_cons.mp order
      rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,ih tail (fun g m=>cap g (by simp [m]))⟩
      intro b bm eq
      obtain ⟨g,gm,rfl⟩:=List.mem_map.mp bm
      have r:=head g gm
      have e:=congrArg Prod.fst eq
      have f:=congrArg (fun x=>x.2.2) eq
      dsimp [denseKey,BatchGroup.asDense] at e f
      unfold BatchGroup.code at r
      omega
  · intro a m
    obtain ⟨b,bm,rfl⟩:=List.mem_map.mp m
    exact cap b bm

theorem debt_groups_total (n P : Nat) (xs : List BatchGroup) (g : GroupSpec n xs)
    (range : ∀ a∈xs,a.high-a.low≤(n : Int) ∧ a.high≤0 ∧ 1≤a.A ∧
      ((P+2)<a.fixed→-(P : Int)-2≤a.firstShift)) :
    denseSum xs≤18*(n+1)*(P+3) := by
  obtain ⟨h,cap⟩:=dense_group_spec n xs g
  have q:=dense_group_bill n (P+2) (n+1) (P+3) (xs.map BatchGroup.asDense) h cap (fun b m=>by
    obtain ⟨a,am,rfl⟩:=List.mem_map.mp m
    have r:=range a am
    dsimp [BatchGroup.asDense]
    split
    · exact dense_width_box n _ _ _ _ _ _ r.1
    · exact debt_dense_width n P _ _ _ _ _ _ r.2.1 r.2.2.1 (r.2.2.2 (by omega)))
  rw [List.map_map] at q
  have e : 9*(P+2+1)*(n+1)=9*(n+1)*(P+3) := by
    rw [show P+2+1=P+3 by omega]; ac_rfl
  rw [e] at q
  unfold denseSum
  change (xs.map (fun g=>g.asDense.width)).sum≤_ at q
  rw [show 18*(n+1)*(P+3)=2*(9*(n+1)*(P+3)) by simp [Nat.mul_assoc]; omega]
  omega

theorem surplus_groups_total (n J : Nat) (xs : List BatchGroup) (g : GroupSpec n xs)
    (range : ∀ a∈xs,(a.fixed : Int)+2≤a.low ∧ a.lastShift≤(a.fixed : Int)+1 ∧ a.B=(J : Int)) :
    denseSum xs≤9*(n+1)*J := by
  obtain ⟨h,cap⟩:=dense_group_spec n xs g
  have q:=dense_group_count n (xs.map BatchGroup.asDense) h cap
  have e:=map_sum_mono xs (fun a=>a.asDense.width) (fun _=>J) (fun a m=>by
    have r:=range a m
    unfold BatchGroup.asDense
    dsimp only
    rw [r.2.2]
    exact surplus_dense_width J a.fixed _ _ _ _ _ r.1 r.2.1)
  have c (xs : List BatchGroup) : (xs.map (fun _=>J)).sum=xs.length*J := by
    induction xs with
    | nil=>simp
    | cons a xs ih=>simp [ih,Nat.add_mul]; omega
  rw [c] at e
  simp only [List.length_map] at q
  exact Nat.le_trans e (Nat.mul_le_mul_right J q)

theorem release_groups_total (n P r : Nat) (xs : List BatchGroup) (g : GroupSpec n xs)
    (range : ∀ a∈xs,a.high-a.low≤(n : Int) ∧ 0≤a.low ∧ a.B=(r : Int) ∧
      (P+r<a.fixed→a.lastShift+r≤(P : Int)+2*r)) :
    denseSum xs≤9*(n+1)*(2*P+3*r+2) := by
  obtain ⟨h,cap⟩:=dense_group_spec n xs g
  have q:=dense_group_bill n (P+r) (n+1) (P+2*r+1) (xs.map BatchGroup.asDense) h cap (fun b m=>by
    obtain ⟨a,am,rfl⟩:=List.mem_map.mp m
    have e:=range a am
    dsimp [BatchGroup.asDense]
    split
    · exact dense_width_box n _ _ _ _ _ _ e.1
    · rw [e.2.2.1]
      exact release_dense_width P r _ _ _ _ _ e.2.1 (e.2.2.2 (by omega)))
  rw [List.map_map] at q
  have e : 9*(P+r+1)*(n+1)=9*(n+1)*(P+r+1) := by ac_rfl
  rw [e] at q
  unfold denseSum
  change (xs.map (fun g=>g.asDense.width)).sum≤_ at q
  rw [show 2*P+3*r+2=(P+r+1)+(P+2*r+1) by omega,Nat.mul_add]
  omega

#print axioms dense_width_box
#print axioms debt_dense_width
#print axioms surplus_dense_width
#print axioms release_dense_width
#print axioms encoded_group_inj
#print axioms dense_group_spec
#print axioms debt_groups_total
#print axioms surplus_groups_total
#print axioms release_groups_total

-- Actual C++ endpoint expressions guarantee the narrow bounds used above.
theorem debt_curve_shift (P a l b N x y h0 K R : Int)
    (Nsmall : 1≤N ∧ N≤2) (hx : 0≤x ∧ x≤N) (hy : 0≤y ∧ y≤N)
    (hbit : 0≤h0 ∧ h0≤1) (band : a+l≤P ∨ b≤P)
    (keq : K=a+l-x+y) (req : R=b+N-x-h0) (notSmall : P+2<K) :
    -P-2≤ -R := by omega

theorem surplus_curve_shift (b N x h0 K R inc : Int)
    (hb : 0≤b) (hx : x≤N) (hh : h0≤1) (hi : 0≤inc)
    (req : R=b+N-x-h0+inc) : K-R≤K+1 := by omega

theorem release_curve_shift (P a l b r H d B A C : Int)
    (hr : 0≤r) (hd : 0≤d ∧ d≤r) (hh : 0≤H ∧ H≤r)
    (hb : 0≤b) (hp : a+l≤P ∨ b≤P)
    (be : B=b+r-d-H) (ae : A=a-d+max 0 (-B)) (ce : C=max 0 B)
    (notSmall : P+r<C) : A+l+r≤P+2*r := by
  rcases chain_group_band P a l b r H d B A C hr hd hh hb hp be ae ce with e|e
  · exact e
  · omega

structure OrdinaryGroups where
  P : Nat
  J : Nat
  r : Nat
  debt : List BatchGroup
  extra : List BatchGroup
  release : List BatchGroup
deriving DecidableEq, Repr

def OrdinaryGroups.width (s : OrdinaryGroups) := 4*s.P+3*(s.J+s.r)+14

def OrdinaryGroups.rowBill (s : OrdinaryGroups) :=
  denseSum s.debt+denseSum s.extra+denseSum s.release

def OrdinaryGroups.ok (n : Nat) (s : OrdinaryGroups) : Prop :=
  GroupSpec n s.debt ∧ GroupSpec n s.extra ∧ GroupSpec n s.release ∧
  (∀ a∈s.debt,a.high-a.low≤(n : Int) ∧ a.high≤0 ∧ 1≤a.A ∧
      ((s.P+2)<a.fixed→-(s.P : Int)-2≤a.firstShift)) ∧
  (∀ a∈s.extra,(a.fixed : Int)+2≤a.low ∧ a.lastShift≤(a.fixed : Int)+1 ∧ a.B=(s.J : Int)) ∧
  (∀ a∈s.release,a.high-a.low≤(n : Int) ∧ 0≤a.low ∧ a.B=(s.r : Int) ∧
      (s.P+s.J+3+s.r<a.fixed→a.lastShift+s.r≤(s.P+s.J+3 : Int)+2*s.r))

theorem ordinary_site_rows (n : Nat) (s : OrdinaryGroups) (h : s.ok n) :
    s.rowBill≤9*(n+1)*s.width := by
  obtain ⟨d,e,r,dr,er,rr⟩:=h
  have a:=debt_groups_total n s.P s.debt d dr
  have b:=surplus_groups_total n s.J s.extra e er
  have c:=release_groups_total n (s.P+s.J+3) s.r s.release r (by
    intro x xm; have t:=rr x xm
    exact ⟨t.1,t.2.1,t.2.2.1,by intro h; have z:=t.2.2.2 h; omega⟩)
  have a' : 18*(n+1)*(s.P+3)=9*(n+1)*(2*s.P+6) := by
    rw [show 2*s.P+6=2*(s.P+3) by omega]
    calc
      _=(2*9)*((n+1)*(s.P+3)):=by simp [Nat.mul_assoc]
      _=_:=by ac_rfl
  rw [a'] at a
  unfold OrdinaryGroups.rowBill OrdinaryGroups.width
  have q:=Nat.add_le_add (Nat.add_le_add a b) c
  rw [←Nat.mul_add,←Nat.mul_add] at q
  rw [show 4*s.P+3*(s.J+s.r)+14=(2*s.P+6)+s.J+(2*(s.P+s.J+3)+3*s.r+2) by omega]
  exact q

theorem ordinary_rows_total (n : Nat) (ss : List OrdinaryGroups)
    (ok : ∀ s∈ss,s.ok n)
    (p : (ss.map OrdinaryGroups.P).sum≤883*n)
    (w : (ss.map (fun s=>s.J+s.r)).sum≤n) (len : ss.length≤n) :
    (ss.map OrdinaryGroups.rowBill).sum≤31941*n*(n+1) := by
  have q:=map_sum_mono ss OrdinaryGroups.rowBill (fun s=>9*(n+1)*s.width)
    (fun s m=>ordinary_site_rows n s (ok s m))
  rw [map_sum_mul] at q
  have bill : (ss.map OrdinaryGroups.width).sum≤3549*n := by
    unfold OrdinaryGroups.width
    rw [map_sum_add,map_sum_add,map_sum_mul,map_sum_mul]
    have const_sum (ys : List OrdinaryGroups) : (ys.map (fun _=>14)).sum=14*ys.length := by
      induction ys with
      | nil=>rfl
      | cons y ys ih=>simp [ih]; omega
    rw [const_sum]
    omega
  have e:=Nat.mul_le_mul_left (9*(n+1)) bill
  exact Nat.le_trans q (Nat.le_trans e (by
    rw [show 9*(n+1)*(3549*n)=31941*n*(n+1) by
      calc
        _=(9*3549)*(n*(n+1)):=by ac_rfl
        _=_:=by simp [Nat.mul_assoc]]
    exact Nat.le_refl _))

-- All three batches before any semantic sorting refinement: full box
-- gives the first exact entrance exception at most 9(n+1)^2 per mode.
theorem initial_group_rows (n : Nat) (xs : List BatchGroup) (g : GroupSpec n xs)
    (range : ∀ a∈xs,a.high-a.low≤(n : Int)) :
    denseSum xs≤9*(n+1)*(n+1) := by
  obtain ⟨h,cap⟩:=dense_group_spec n xs g
  have q:=dense_group_count n (xs.map BatchGroup.asDense) h cap
  simp only [List.length_map] at q
  have e:=map_sum_mono xs (fun a=>a.asDense.width) (fun _=>n+1) (fun a m=>dense_width_box n _ _ _ _ _ _ (range a m))
  have c (ys : List BatchGroup) : (ys.map (fun _=>n+1)).sum=ys.length*(n+1) := by
    induction ys with
    | nil=>simp
    | cons a xs ih=>simp [ih,Nat.add_mul]; omega
  rw [c] at e
  exact Nat.le_trans e (Nat.mul_le_mul_right (n+1) q)

-- Counting-sort loop charges, independent of how many distinct keys occur.
def radixBill (m span : Nat) := 4*m+2*span

theorem radix_two_bill (n m shifts groups : Nat)
    (s:shifts≤2*n+7) (g:groups≤9*n+9) :
    radixBill m shifts+radixBill m groups≤10*m+32*(n+1) := by
  unfold radixBill; omega

#print axioms debt_curve_shift
#print axioms surplus_curve_shift
#print axioms release_curve_shift
#print axioms ordinary_site_rows
#print axioms ordinary_rows_total
#print axioms initial_group_rows
#print axioms radix_two_bill

end P2775Temporal.AFBridge