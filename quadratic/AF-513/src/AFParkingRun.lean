import AFParkingBase
namespace P2775Temporal.AFBridge

def regularRange (K : Nat) (xs : List SchedUnit) (l r : Nat) : Prop :=
  ∀ (i : Nat) (u : SchedUnit),l≤i→i<r→xs[i]?=some u→u.T+3*u.w<K

def regularInv (K : Nat) (seen : List SchedUnit) (a : ScheduleAcc) : Prop :=
  a.i=seen.length ∧ a.start≤a.i ∧ regularRange K seen a.start a.i ∧
  ∀ b∈a.blocks,b.first<b.last ∧ b.last≤a.start ∧
    (b.last=b.first+1 ∨ regularRange K seen b.first b.last)

theorem regular_extend_old (K l r : Nat) (xs : List SchedUnit) (u : SchedUnit)
    (h : regularRange K xs l r) (bound : r≤xs.length) :
    regularRange K (xs++[u]) l r := by
  intro i v il ir eq
  rw [List.getElem?_append_left (by omega)] at eq
  exact h i v il ir eq

theorem regular_extend_open (K l : Nat) (xs : List SchedUnit) (u : SchedUnit)
    (h : regularRange K xs l xs.length) (reg : u.T+3*u.w<K) :
    regularRange K (xs++[u]) l (xs.length+1) := by
  intro i v il ir eq
  by_cases hi:i<xs.length
  · rw [List.getElem?_append_left hi] at eq
    exact h i v il hi eq
  · have ie : i=xs.length := by omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _)] at eq
    simp at eq
    simpa [←eq] using reg

theorem regular_cut (K : Nat) (seen : List SchedUnit) (a : ScheduleAcc)
    (h : regularInv K seen a) : regularInv K seen a.cut := by
  obtain ⟨i,le,reg,bl⟩:=h
  unfold ScheduleAcc.cut
  split
  · exact ⟨i,le,reg,bl⟩
  · rename_i ne
    refine ⟨i,Nat.le_refl _,by intro j v lo hi; (try dsimp only at lo hi); omega,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨by dsimp; omega,Nat.le_refl _,Or.inr reg⟩
    · have e:=bl b m
      exact ⟨e.1,Nat.le_trans e.2.1 le,e.2.2⟩

theorem regular_add (K : Nat) (seen : List SchedUnit) (a : ScheduleAcc) (u : SchedUnit)
    (h : regularInv K seen a) (reg : u.T+3*u.w<K) :
    regularInv K (seen++[u]) (a.add u) := by
  obtain ⟨i,le,rr,bl⟩:=h
  unfold ScheduleAcc.add regularInv
  dsimp only
  refine ⟨by simp [i],by omega,?_,?_⟩
  · rw [i]
    exact regular_extend_open _ _ _ _ (by simpa [i] using rr) reg
  · intro b m
    obtain ⟨lt,bound,old⟩:=bl b m
    refine ⟨lt,bound,?_⟩
    rcases old with e|e
    · exact Or.inl e
    · exact Or.inr (regular_extend_old K _ _ seen u e (by omega))

theorem regular_singleton (K : Nat) (seen : List SchedUnit) (a : ScheduleAcc) (u : SchedUnit)
    (h : regularInv K seen a) (start : a.start=a.i) :
    regularInv K (seen++[u]) (a.add u).cut := by
  obtain ⟨i,le,rr,bl⟩:=h
  unfold ScheduleAcc.add ScheduleAcc.cut regularInv
  dsimp only
  rw [if_neg (by omega : a.start≠a.i+1)]
  dsimp only
  refine ⟨by simp [i],Nat.le_refl _,by intro j v lo hi; (try dsimp only at lo hi); omega,?_⟩
  intro b m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨by dsimp; omega,Nat.le_refl _,Or.inl (by dsimp; omega)⟩
  · obtain ⟨lt,bound,old⟩:=bl b m
    refine ⟨lt,by omega,?_⟩
    rcases old with e|e
    · exact Or.inl e
    · exact Or.inr (regular_extend_old K _ _ seen u e (by omega))

theorem regular_cut_start (a : ScheduleAcc) : a.cut.start=a.cut.i := by
  unfold ScheduleAcc.cut
  split <;> simp_all

theorem regular_step (K B : Nat) (seen : List SchedUnit) (a : ScheduleAcc) (u : SchedUnit)
    (h : regularInv K seen a) : regularInv K (seen++[u]) (scheduleStep K B a u) := by
  unfold scheduleStep
  split
  · exact regular_singleton K seen a.cut u (regular_cut K seen a h) (regular_cut_start a)
  · rename_i reg
    split
    · exact regular_add K seen a.cut u (regular_cut K seen a h) (by omega)
    · exact regular_add K seen a u h (by omega)

theorem regular_fold (K B : Nat) (xs seen : List SchedUnit) (a : ScheduleAcc)
    (h : regularInv K seen a) :
    regularInv K (seen++xs) (xs.foldl (scheduleStep K B) a) := by
  induction xs generalizing seen a with
  | nil=>simpa using h
  | cons u xs ih =>
    have q:=ih (seen++[u]) (scheduleStep K B a u) (regular_step K B seen a u h)
    simpa [List.append_assoc] using q

theorem regular_schedule (K B : Nat) (xs : List SchedUnit) :
    regularInv K xs (scheduleRun K B xs) := by
  have h : regularInv K [] scheduleEmpty := by
    simp [regularInv,scheduleEmpty,regularRange]
  have q:=regular_fold K B xs [] scheduleEmpty h
  unfold scheduleRun
  apply regular_cut
  simpa using q

theorem nonsingleton_regular (K B : Nat) (xs : List SchedUnit)
    (b : SchedBlock) (m : b∈(scheduleRun K B xs).blocks)
    (notSingle : b.first+1<b.last) :
    regularRange K xs b.first b.last := by
  have h:=regular_schedule K B xs
  rcases (h.2.2.2 b m).2.2 with e|e
  · omega
  · exact e

#print axioms regular_extend_old
#print axioms regular_extend_open
#print axioms regular_cut
#print axioms regular_add
#print axioms regular_singleton
#print axioms regular_step
#print axioms regular_fold
#print axioms regular_schedule
#print axioms nonsingleton_regular

theorem windows_current (k : Nat) (xs : List Nat) (kp : 1≤k) :
    ∀ (i w z : Nat),xs[i]?=some w→(windows k xs)[i]?=some z→w≤z := by
  induction xs with
  | nil=>intro i w z hw; simp at hw
  | cons a xs ih=>
    intro i w z hw hz
    cases i with
    | zero =>
      have hk : k=k-1+1 := by omega
      have first : ((a::xs).take k).sum=a+(xs.take (k-1)).sum := by
        cases k with
        | zero=>omega
        | succ k=>simp
      simp [windows] at hw hz
      rw [←hw,←hz,first]
      omega
    | succ i=>
      apply ih i w z
      · simpa using hw
      · simpa [windows] using hz

theorem backwards_window_site (k : Nat) (xs : List Nat) (kp : 1≤k)
    (i w z : Nat) (hi : i<xs.length) (hw : xs[i]?=some w)
    (hz : ((windows k xs.reverse).reverse)[i]?=some z) : w≤z := by
  have len := window_length k xs.reverse
  have j : xs.length-1-i<xs.reverse.length := by simp; omega
  rw [List.getElem?_reverse (by rw [len,List.length_reverse]; exact hi),len,List.length_reverse] at hz
  have jrev: xs.reverse.length-1-(xs.length-1-i)=i := by simp; omega
  have hw' : xs.reverse[xs.length-1-i]?=some w := by
    rw [List.getElem?_reverse (by omega)]
    rw [show xs.length-1-(xs.length-1-i)=i by omega]
    exact hw
  exact windows_current k xs.reverse kp _ _ _ hw' hz

theorem thresholds_site (n : Nat) (xs : List Nat) (i w T : Nat)
    (hi : i<xs.length) (hw : xs[i]?=some w)
    (ht : (thresholds n xs)[i]?=some T) :
    (i<8→T=n) ∧ (8≤i→8*w≤T) := by
  let W:=(windows 9 xs.reverse).reverse
  have len : W.length=xs.length := by simp [W,window_length]
  have zidx : i<W.length := by omega
  let z:=W[i]
  have hz : W[i]?=some z := List.getElem?_eq_getElem zidx
  have wz := backwards_window_site 9 xs (by decide) i w z hi hw hz
  unfold thresholds at ht
  change ((W.zipIdx 0).map (fun (w,i)=>if i<8 then n else 8*(1+w)))[i]?=some T at ht
  rw [List.getElem?_map,List.getElem?_zipIdx,hz] at ht
  simp at ht
  constructor
  · intro a; simp [a] at ht; omega
  · intro a; simp [show ¬i<8 by omega] at ht; omega

theorem nonsingleton_light (n K B k : Nat) (xs : List SchedUnit)
    (actual : xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (kn : K≤n) (kk : K≤k) (b : SchedBlock)
    (m : b∈(scheduleRun K B xs).blocks) (notSingle : b.first+1<b.last)
    (i : Nat) (u : SchedUnit) (lo : b.first≤i) (hi : i<b.last) (hu : xs[i]?=some u) :
    8≤i ∧ 8*u.w<k := by
  have r:=nonsingleton_regular K B xs b m notSingle i u lo hi hu
  obtain ⟨ix,e⟩:=List.getElem?_eq_some.mp hu
  have hw : (xs.map SchedUnit.w)[i]?=some u.w := by rw [List.getElem?_map,hu]; rfl
  have ht : (thresholds n (xs.map SchedUnit.w))[i]?=some u.T := by
    rw [←actual,List.getElem?_map,hu]; rfl
  have q:=thresholds_site n (xs.map SchedUnit.w) i u.w u.T (by simp; exact ix) hw ht
  have ii : 8≤i := by
    by_cases t : i<8
    · have z:=q.1 t; omega
    · omega
  have w:=q.2 ii
  omega

#print axioms windows_current
#print axioms backwards_window_site
#print axioms thresholds_site
#print axioms nonsingleton_light

structure ParkingGeometry (k D final : Nat) (stations : List Nat) : Prop where
  k8 : 8≤k
  zero : 0∈stations
  last : final∈stations
  cap : ∀ p∈stations,p≤final
  finalD : final<D
  next : ∀ p∈stations,p<final→∃ q∈stations,p<q ∧ 8*(q-p)<k

def parkNext (k D : Nat) (stations : List Nat) (p : Nat) :=
  predecessor (min (D-1) (p+k-3)) stations

theorem park_next_advance {k D final : Nat} {stations : List Nat}
    (g : ParkingGeometry k D final stations) (p : Nat) (mem : p∈stations)
    (nonfinal : p<final) :
    let q:=parkNext k D stations p
    q∈stations ∧ p<q ∧ (q=final ∨ k≤2*(q-p)) := by
  let q:=parkNext k D stations p
  have qm : q∈stations := predecessor_member _ _ g.zero
  have qc:=g.cap q qm
  have c:=g.cap p mem
  have f:=g.finalD
  have k8:=g.k8
  change q∈stations ∧ p<q ∧ (q=final ∨ k≤2*(q-p))
  by_cases eq:q=final
  · exact ⟨qm,by omega,Or.inl eq⟩
  · obtain ⟨r,rm,rq,gap⟩:=g.next q qm (by omega)
    have strong:=predecessor_strong_step k D p q r final stations g.k8 f rfl rm
      ⟨rq,g.cap r rm⟩ gap
    exact ⟨qm,by omega,Or.inr strong⟩

def parkSeq (k D final : Nat) (stations : List Nat) : Nat→Nat→List Nat
  | 0,_=>[]
  | fuel+1,p=> if p=final then [p] else
    p::parkSeq k D final stations fuel (parkNext k D stations p)

theorem park_seq_correct {k D final : Nat} {stations : List Nat}
    (g : ParkingGeometry k D final stations) (fuel p : Nat) (pm : p∈stations)
    (enough : D-p+1≤fuel) :
    let xs:=parkSeq k D final stations fuel p
    xs.head?=some p ∧ xs.getLast?=some final ∧
      (∀ q∈xs,q∈stations) ∧ k*xs.length≤2*k+2*(D-p) := by
  induction fuel generalizing p with
  | zero=>omega
  | succ fuel ih=>
    simp only [parkSeq]
    split
    · rename_i eq
      simp [eq,g.last]
      omega
    · rename_i ne
      have c:=g.cap p pm
      have f:=g.finalD
      let q:=parkNext k D stations p
      obtain ⟨qm,advance,strong⟩:=park_next_advance g p pm (by omega)
      change q∈stations at qm
      change p<q at advance
      change q=final ∨ k≤2*(q-p) at strong
      have qc:=g.cap q qm
      have suf : D-q+1≤fuel := by omega
      have t:=ih q qm suf
      dsimp only at t
      let zs:=parkSeq k D final stations fuel q
      change zs.head?=some q ∧ zs.getLast?=some final ∧ (∀ r∈zs,r∈stations) ∧ k*zs.length≤2*k+2*(D-q) at t
      have nz:zs≠[] := by intro e; simp [e] at t
      change (p::zs).head?=some p ∧ (p::zs).getLast?=some final ∧
        (∀ r∈p::zs,r∈stations) ∧ k*(p::zs).length≤2*k+2*(D-p)
      refine ⟨rfl,?_,?_,?_⟩
      · cases h:zs with
        | nil=>contradiction
        | cons a as=>simpa [h] using t.2.1
      · intro r m
        rcases List.mem_cons.mp m with rfl|m
        · exact pm
        · exact t.2.2.1 r m
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
        rcases strong with eq|strong
        · have one : zs=[final] := by
            dsimp [zs]
            rw [eq]
            cases fuel with
            | zero=>omega
            | succ j=>simp [parkSeq]
          simp [one]
          omega
        · have w:=t.2.2.2
          omega

def parkStart (D : Nat) (stations : List Nat) (a : Nat) :=
  predecessor (min (D-1) (a-2)) stations

def parkRow (k D final : Nat) (stations : List Nat) (a : Nat) :=
  parkSeq k D final stations (D+1) (parkStart D stations a)

theorem park_row_correct {k D final : Nat} {stations : List Nat}
    (g : ParkingGeometry k D final stations) (a : Nat) :
    (parkRow k D final stations a).getLast?=some final ∧
      k*(parkRow k D final stations a).length≤2*k+2*D := by
  have m:parkStart D stations a∈stations := predecessor_member _ _ g.zero
  have h:=park_seq_correct g (D+1) (parkStart D stations a) m (by omega)
  change _ ∧ _ ∧ _ ∧ k*(parkRow k D final stations a).length≤2*k+2*(D-parkStart D stations a) at h
  exact ⟨h.2.1,by omega⟩

theorem park_constructor_cells {k D final : Nat} {stations : List Nat}
    (g : ParkingGeometry k D final stations) :
    ((List.range' 2 (k-2)).map (fun a=>(parkRow k D final stations a).length)).sum≤2*k+2*D := by
  apply parking_total_cells k D (by have e:=g.k8; omega)
  · simp
  · intro len m
    obtain ⟨a,am,rfl⟩:=List.mem_map.mp m
    exact (park_row_correct g a).2

#print axioms park_next_advance
#print axioms park_seq_correct
#print axioms park_row_correct
#print axioms park_constructor_cells

def cutsFrom (p : Nat) : List Nat→List Nat
  | []=>[p]
  | d::ds=>p::cutsFrom (p+d) ds

def stationsFrom (p : Nat) : List Nat→List Nat
  | []=>[]
  | d::ds=>p::stationsFrom (p+d) ds

theorem cuts_stations (p : Nat) (gaps : List Nat) :
    cutsFrom p gaps=stationsFrom p gaps++[p+gaps.sum] := by
  induction gaps generalizing p with
  | nil=>simp [cutsFrom,stationsFrom]
  | cons d ds ih=>simp [cutsFrom,stationsFrom,ih,Nat.add_assoc]

theorem stations_length (p : Nat) (gaps : List Nat) :
    (stationsFrom p gaps).length=gaps.length := by
  induction gaps generalizing p with
  | nil=>rfl
  | cons d ds ih=>simp [stationsFrom,ih]

theorem stations_head {p : Nat} {gaps : List Nat} (h : gaps≠[]) :
    p∈stationsFrom p gaps := by
  cases gaps <;> simp_all [stationsFrom]

theorem stations_geometry (k p : Nat) (gaps : List Nat) (nonempty : gaps≠[])
    (positive : ∀ d∈gaps,1≤d)
    (light : ∀ d∈gaps,8*d<k) :
    ∃ final, (stationsFrom p gaps).getLast?=some final ∧ p≤final ∧ final<p+gaps.sum ∧
      final∈stationsFrom p gaps ∧ (∀ q∈stationsFrom p gaps,q≤final) ∧
      ∀ q∈stationsFrom p gaps,q<final→∃ r∈stationsFrom p gaps,q<r ∧ 8*(r-q)<k := by
  induction gaps generalizing p with
  | nil=>contradiction
  | cons d ds ih =>
    have dp:=positive d (by simp)
    have dl:=light d (by simp)
    by_cases nil:ds=[]
    · subst ds
      refine ⟨p,by simp [stationsFrom],Nat.le_refl _,by simp; omega,by simp [stationsFrom],?_,?_⟩
      · intro q m; simp [stationsFrom] at m; omega
      · intro q m lt; simp [stationsFrom] at m; omega
    · obtain ⟨f,last,lo,hi,fm,cap,next⟩:=ih (p+d) nil (fun x m=>positive x (by simp [m])) (fun x m=>light x (by simp [m]))
      refine ⟨f,?_,by omega,by simp; omega,?_,?_,?_⟩
      · simp [stationsFrom,List.getLast?_cons,last]
      · exact List.mem_cons_of_mem _ fm
      · intro q m
        rw [stationsFrom] at m
        rcases List.mem_cons.mp m with rfl|m
        · omega
        · exact cap q m
      · intro q m lt
        rw [stationsFrom] at m
        rcases List.mem_cons.mp m with rfl|m
        · refine ⟨q+d,?_,by omega,by omega⟩
          exact List.mem_cons_of_mem _ (stations_head nil)
        · obtain ⟨r,rm,qr,rg⟩:=next q m lt
          exact ⟨r,List.mem_cons_of_mem _ rm,qr,rg⟩

theorem parking_geometry_from_gaps (k : Nat) (gaps : List Nat)
    (nonempty : gaps≠[]) (positive : ∀ d∈gaps,1≤d) (light : ∀ d∈gaps,8*d<k) :
    ∃ final, (stationsFrom 0 gaps).getLast?=some final ∧
      ParkingGeometry k gaps.sum final (stationsFrom 0 gaps) := by
  obtain ⟨f,last,lo,hi,fm,cap,next⟩:=stations_geometry k 0 gaps nonempty positive light
  have any : ∃ d∈gaps,1≤d ∧ 8*d<k := by
    cases gaps with
    | nil=>contradiction
    | cons d ds=>exact ⟨d,by simp,positive d (by simp),light d (by simp)⟩
  obtain ⟨d,dm,dp,dl⟩:=any
  exact ⟨f,last,⟨by omega,stations_head nonempty,fm,cap,by omega,next⟩⟩

def blockUnits (xs : List SchedUnit) (b : SchedBlock) :=
  (xs.take b.last).drop b.first

theorem block_unit_mem (xs : List SchedUnit) (b : SchedBlock) (u : SchedUnit)
    (m : u∈blockUnits xs b) :
    ∃ i,b.first≤i ∧ i<b.last ∧ xs[i]?=some u := by
  obtain ⟨j,h,e⟩:=List.mem_iff_getElem.mp m
  have q:=(List.getElem?_eq_getElem h).trans (congrArg some e)
  unfold blockUnits at q
  rw [List.getElem?_drop,List.getElem?_take] at q
  split at q
  · rename_i reg
    exact ⟨b.first+j,by omega,reg,q⟩
  · contradiction

def unitGapShape (us : List SchedUnit) (gaps : List Nat) : Prop :=
  gaps.length=us.length ∧
  ∀ (j d : Nat) (u : SchedUnit),gaps[j]?=some d→us[j]?=some u→1≤d ∧ d≤u.w

theorem block_gaps_light (n K B k : Nat) (xs : List SchedUnit)
    (actual : xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (kn : K≤n) (kk : K≤k) (b : SchedBlock)
    (m : b∈(scheduleRun K B xs).blocks) (notSingle : b.first+1<b.last)
    (gaps : List Nat) (shape : unitGapShape (blockUnits xs b) gaps) :
    ∀ d∈gaps,1≤d ∧ 8*d<k := by
  intro d dm
  obtain ⟨j,h,e⟩:=List.mem_iff_getElem.mp dm
  have hu:j<(blockUnits xs b).length := by rw [←shape.1]; exact h
  let u:=(blockUnits xs b)[j]
  have q:=(List.getElem?_eq_getElem h).trans (congrArg some e)
  have ueq : (blockUnits xs b)[j]?=some u := List.getElem?_eq_getElem hu
  have sh:=shape.2 j d u q ueq
  have um : u∈blockUnits xs b := List.mem_iff_getElem.mpr ⟨j,hu,rfl⟩
  obtain ⟨i,lo,hi,uz⟩:=block_unit_mem xs b u um
  have l:=nonsingleton_light n K B k xs actual kn kk b m notSingle i u lo hi uz
  omega

theorem block_parking_geometry (n K B k : Nat) (xs : List SchedUnit)
    (actual : xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (kn : K≤n) (kk : K≤k) (kb : K≤B) (b : SchedBlock)
    (m : b∈(scheduleRun K B xs).blocks) (notSingle : b.first+1<b.last)
    (gaps : List Nat) (shape : unitGapShape (blockUnits xs b) gaps) :
    ∃ final,(stationsFrom 0 gaps).getLast?=some final ∧
      ParkingGeometry k gaps.sum final (stationsFrom 0 gaps) ∧
      ((List.range' 2 (k-2)).map fun a=>(parkRow k gaps.sum final (stationsFrom 0 gaps) a).length).sum≤2*k+2*gaps.sum := by
  have p:=partition_bounds (schedule_partition kb xs).1 b m
  have len : (blockUnits xs b).length=b.last-b.first := by simp [blockUnits,List.length_take,Nat.min_eq_left p.2]
  have ne : gaps≠[] := by
    intro e
    have q:=shape.1
    rw [len,e] at q
    simp at q
    omega
  have h:=block_gaps_light n K B k xs actual kn kk b m notSingle gaps shape
  obtain ⟨f,e,g⟩:=parking_geometry_from_gaps k gaps ne (fun d dm=>(h d dm).1) (fun d dm=>(h d dm).2)
  exact ⟨f,e,g,park_constructor_cells g⟩

#print axioms cuts_stations
#print axioms stations_length
#print axioms stations_geometry
#print axioms parking_geometry_from_gaps
#print axioms block_unit_mem
#print axioms block_gaps_light
#print axioms block_parking_geometry

def sweepAdvance (u cur : Nat) : List Nat→Nat×List Nat
  | []=>(cur,[])
  | x::xs=>if x=u then (x,xs) else (cur,x::xs)

structure SweepInv (stations : List Nat) (u cur : Nat) (rem : List Nat) : Prop where
  curLe : cur≤u
  curMem : cur∈stations
  lower : ∀ x∈rem,u≤x
  cover : ∀ x∈stations,x≤cur ∨ x∈rem
  sub : ∀ x∈rem,x∈stations
  strict : rem.Pairwise (fun x y=>x<y)

theorem sweep_transition (stations : List Nat) (u cur : Nat) (rem : List Nat)
    (h : SweepInv stations u cur rem) :
    let (c,rs):=sweepAdvance u cur rem
    c=predecessor u stations ∧ SweepInv stations (u+1) c rs := by
  have zeroLike : predecessor u stations=0 ∨ predecessor u stations∈stations := by
    -- The current station is nonnegative; if predecessor=0 it is no larger.
    have aux (xs : List Nat) : predecessor u xs=0 ∨ predecessor u xs∈xs := by
      induction xs with
      | nil=>simp [predecessor]
      | cons a xs ih=>
        unfold predecessor
        split
        · rw [Nat.max_def]
          split
          · rcases ih with z|m
            · exact Or.inl z
            · exact Or.inr (List.mem_cons_of_mem _ m)
          · exact Or.inr (by simp)
        · rcases ih with z|m
          · exact Or.inl z
          · exact Or.inr (List.mem_cons_of_mem _ m)
    exact aux stations
  have predBound:=predecessor_bound u stations
  have eq_of (c : Nat) (cm : c∈stations) (cl : c≤u)
      (maximal : ∀ x∈stations,x≤u→x≤c) : c=predecessor u stations := by
    have e:=predBound.2 c cm cl
    rcases zeroLike with z|m
    · omega
    · have q:=maximal _ m predBound.1; omega
  cases rem with
  | nil=>
    refine ⟨eq_of cur h.curMem h.curLe (fun x m _=>?_),
      ⟨by have e:=h.curLe; omega,h.curMem,by simp,h.cover,by simp,by simp⟩⟩
    have e:=h.cover x m
    simpa using e
  | cons x xs=>
    dsimp [sweepAdvance]
    have xlow:=h.lower x (by simp)
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp h.strict
    by_cases eq:x=u
    · simp [eq]
      have xm:=h.sub x (by simp)
      have low:∀ y∈xs,u+1≤y := fun y m=>by have z:=head y m; omega
      have cover:∀ y∈stations,y≤u ∨ y∈xs := by
        intro y m
        rcases h.cover y m with a|m
        · exact Or.inl (Nat.le_trans a h.curLe)
        · rcases List.mem_cons.mp m with rfl|m
          · exact Or.inl (by omega)
          · exact Or.inr m
      refine ⟨eq_of u (by simpa [eq] using xm) (Nat.le_refl _) (fun y m _=>by omega),
        ⟨by omega,by simpa [eq] using xm,low,cover,(fun y m=>h.sub y (by simp [m])),tail⟩⟩
    · simp [eq]
      have low:∀ y∈x::xs,u+1≤y := by
        intro y m
        rcases List.mem_cons.mp m with rfl|m
        · omega
        · have z:=head y m; omega
      refine ⟨eq_of cur h.curMem h.curLe ?_,⟨by have e:=h.curLe; omega,h.curMem,low,h.cover,h.sub,h.strict⟩⟩
      intro y m le
      rcases h.cover y m with e|v
      · exact e
      · have e:=low y v; omega

def sweepLast (u fuel cur : Nat) (rem : List Nat) : List Nat :=
  match fuel with
  | 0=>[]
  | f+1=>
    let (c,rs):=sweepAdvance u cur rem
    c::sweepLast (u+1) f c rs

theorem sweep_last_length (u fuel cur : Nat) (rem : List Nat) :
    (sweepLast u fuel cur rem).length=fuel := by
  induction fuel generalizing u cur rem with
  | zero=>rfl
  | succ fuel ih=>simp [sweepLast,ih]

theorem sweep_last_exact (stations : List Nat) (u fuel cur : Nat) (rem : List Nat)
    (h : SweepInv stations u cur rem) :
    ∀ j<fuel,(sweepLast u fuel cur rem)[j]?=some (predecessor (u+j) stations) := by
  induction fuel generalizing u cur rem with
  | zero=>intro j; omega
  | succ fuel ih=>
    intro j jn
    have e:=sweep_transition stations u cur rem h
    let q:=sweepAdvance u cur rem
    change q.1=predecessor u stations ∧ SweepInv stations (u+1) q.1 q.2 at e
    change (q.1::sweepLast (u+1) fuel q.1 q.2)[j]?=_
    cases j with
    | zero=>simp [e.1]
    | succ j=>
      have f:=ih (u+1) q.1 q.2 e.2 j (by omega)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using f

theorem stations_lower (p : Nat) (gaps : List Nat) :
    ∀ x∈stationsFrom p gaps,p≤x := by
  induction gaps generalizing p with
  | nil=>simp [stationsFrom]
  | cons a as ih=>
    intro x m
    rw [stationsFrom] at m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have e:=ih (p+a) x m; omega

theorem stations_strict (p : Nat) (gaps : List Nat) (pos : ∀ d∈gaps,1≤d) :
    (stationsFrom p gaps).Pairwise (fun x y=>x<y) := by
  induction gaps generalizing p with
  | nil=>simp [stationsFrom]
  | cons a as ih=>
    rw [stationsFrom,List.pairwise_cons]
    refine ⟨?_,ih (p+a) (fun d m=>pos d (by simp [m]))⟩
    intro x m
    have e:=stations_lower (p+a) as x m
    have h:=pos a (by simp)
    omega

theorem last_array_exact (gaps : List Nat) (ne : gaps≠[]) (pos : ∀ d∈gaps,1≤d) :
    let sts:=stationsFrom 0 gaps
    let arr:=sweepLast 0 gaps.sum 0 sts.tail
    arr.length=gaps.sum ∧ ∀ j<gaps.sum,arr[j]?=some (predecessor j sts) := by
  cases gaps with
  | nil=>contradiction
  | cons d ds =>
    let sts:=stationsFrom 0 (d::ds)
    have shape:sts=0::stationsFrom d ds := by simp [sts,stationsFrom]
    have h : SweepInv sts 0 0 sts.tail := by
      rw [shape]
      simp only [List.tail_cons]
      exact ⟨by decide,by simp,fun _ _=>by omega,
        (fun x m=>by rcases List.mem_cons.mp m with rfl|m <;> simp [m]),
        (fun x m=>by simp [m]),stations_strict d ds (fun a am=>pos a (by simp [am]))⟩
    refine ⟨sweep_last_length _ _ _ _,?_⟩
    intro j hj
    have e:=sweep_last_exact sts 0 (d::ds).sum 0 sts.tail h j hj
    simpa [sts] using e

#print axioms sweep_transition
#print axioms sweep_last_length
#print axioms sweep_last_exact
#print axioms stations_lower
#print axioms stations_strict
#print axioms last_array_exact

theorem final_station_gap (k p : Nat) (gaps : List Nat) (nonempty : gaps≠[])
    (positive : ∀ d∈gaps,1≤d) (light : ∀ d∈gaps,8*d<k)
    (final : Nat) (last : (stationsFrom p gaps).getLast?=some final) :
    1≤p+gaps.sum-final ∧ 8*(p+gaps.sum-final)<k := by
  induction gaps generalizing p with
  | nil=>contradiction
  | cons d ds ih=>
    by_cases ne:ds=[]
    · subst ds
      simp [stationsFrom] at last
      have a:=positive d (by simp)
      have b:=light d (by simp)
      simp [←last]
      omega
    · have nz:(stationsFrom (p+d) ds).getLast?≠none := by
        have h:=stations_head (p:=p+d) ne
        cases e:(stationsFrom (p+d) ds).getLast? with
        | none =>
          have z:stationsFrom (p+d) ds=[] := by
            cases z':stationsFrom (p+d) ds with
            | nil=>rfl
            | cons x xs=>simp [z',List.getLast?_cons] at e
          simp [z] at h
        | some f=>simp
      have last' : (stationsFrom (p+d) ds).getLast?=some final := by
        rw [stationsFrom,List.getLast?_cons] at last
        cases h:(stationsFrom (p+d) ds).getLast? with
        | none=>contradiction
        | some f=>simp [h] at last; simpa [last]
      have e:=ih (p+d) ne (fun a m=>positive a (by simp [m])) (fun a m=>light a (by simp [m])) last'
      simpa [Nat.add_assoc] using e

structure NeedState where
  reach : Nat
  q : Nat
  rem : List Nat
deriving DecidableEq, Repr

def needUntil (k cut : Nat) (reach q : Nat) : List Nat→NeedState
  | []=>⟨reach,q,[]⟩
  | p::ps=>if cut≤reach then ⟨reach,q,p::ps⟩ else needUntil k cut (p+k-1) (q+1) ps

def canReach (k D reach : Nat) (xs : List Nat) :=
  D≤reach ∨ ∃ p∈xs,D≤p+k-1

theorem need_until_safe (k D cut reach q : Nat) (xs : List Nat)
    (cd : cut≤D) (can : canReach k D reach xs) :
    let t:=needUntil k cut reach q xs
    cut≤t.reach ∧ canReach k D t.reach t.rem ∧
      q≤t.q ∧ t.q+t.rem.length=q+xs.length := by
  induction xs generalizing reach q with
  | nil =>
    have e:D≤reach := by simpa [canReach] using can
    exact ⟨by change cut≤reach; omega,can,Nat.le_refl _,rfl⟩
  | cons p ps ih =>
    simp only [needUntil]
    split
    · rename_i le
      exact ⟨le,can,Nat.le_refl _,rfl⟩
    · rename_i nle
      have can' : canReach k D (p+k-1) ps := by
        rcases can with a|a
        · omega
        · obtain ⟨v,mem,le⟩:=a
          rcases List.mem_cons.mp mem with rfl|mem
          · exact Or.inl le
          · exact Or.inr ⟨v,mem,le⟩
      have e:=ih _ (q+1) can'
      dsimp only at e
      exact ⟨e.1,e.2.1,by omega,by simp; omega⟩

def fillNeed (k : Nat) : List Nat→NeedState→List Nat×NeedState
  | [],a=>([],a)
  | cut::cuts,a=>
    let t:=needUntil k cut a.reach a.q a.rem
    let (ns,z):=fillNeed k cuts t
    (t.q::ns,z)

theorem fill_need_safe (k D : Nat) (cuts : List Nat) (a : NeedState)
    (bounds : ∀ c∈cuts,c≤D) (can : canReach k D a.reach a.rem) :
    let t:=fillNeed k cuts a
    t.1.length=cuts.length ∧ canReach k D t.2.reach t.2.rem ∧
      a.q≤t.2.q ∧ t.2.q+t.2.rem.length=a.q+a.rem.length := by
  induction cuts generalizing a with
  | nil=>exact ⟨rfl,can,Nat.le_refl _,rfl⟩
  | cons c cuts ih=>
    let a':=needUntil k c a.reach a.q a.rem
    have e:=need_until_safe k D c a.reach a.q a.rem (bounds c (by simp)) can
    change c≤a'.reach ∧ canReach k D a'.reach a'.rem ∧
      a.q≤a'.q ∧ a'.q+a'.rem.length=a.q+a.rem.length at e
    have h:=ih a' (fun x m=>bounds x (by simp [m])) e.2.1
    dsimp only at h
    change (a'.q::(fillNeed k cuts a').1).length=(c::cuts).length ∧
      canReach k D (fillNeed k cuts a').2.reach (fillNeed k cuts a').2.rem ∧
      a.q≤(fillNeed k cuts a').2.q ∧
      (fillNeed k cuts a').2.q+(fillNeed k cuts a').2.rem.length=a.q+a.rem.length
    refine ⟨by simp [h.1],h.2.1,by omega,by omega⟩

theorem getlast_mem {α : Type} (xs : List α) (a : α) (h : xs.getLast?=some a) : a∈xs := by
  induction xs with
  | nil=>simp at h
  | cons x xs ih=>
    cases e:xs with
    | nil=>simp [e] at h; simp [e,h]
    | cons y ys=>
      have xh : (y::ys).getLast?=some a := by
        simp [e,List.getLast?_cons] at h ⊢
        exact h
      have m:=ih (by simpa [e] using xh)
      exact List.mem_cons_of_mem _ (by simpa [e] using m)

theorem need_constructor_bound (k D final : Nat) (stations : List Nat) (cuts : List Nat)
    (g : ParkingGeometry k D final stations)
    (targets : ∀ c∈cuts,c≤D) (reach : D≤final+k-1) :
    let sq:=parkRow k D final stations (k-1)
    let x:=fillNeed k cuts ⟨k-1,0,sq⟩
    x.1.length=cuts.length ∧ x.2.q≤sq.length := by
  let sq:=parkRow k D final stations (k-1)
  have last: sq.getLast?=some final := (park_row_correct g _).1
  have m := getlast_mem sq final last
  have can:canReach k D (k-1) sq := Or.inr ⟨final,m,reach⟩
  have h:=fill_need_safe k D cuts ⟨k-1,0,sq⟩ targets can
  dsimp only at h
  change (fillNeed k cuts ⟨k-1,0,sq⟩).1.length=cuts.length ∧ (fillNeed k cuts ⟨k-1,0,sq⟩).2.q≤sq.length
  exact ⟨h.1,by omega⟩

#print axioms final_station_gap
#print axioms need_until_safe
#print axioms fill_need_safe
#print axioms getlast_mem
#print axioms need_constructor_bound

end P2775Temporal.AFBridge