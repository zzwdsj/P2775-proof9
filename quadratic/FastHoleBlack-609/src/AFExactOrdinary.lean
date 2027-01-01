import AFAllCandidateCost
namespace P2775Temporal.AFBridge

-- Calls using the actual C++ selectRows dispatch. Small matrix row loop
-- has one or four thresholds; big non-four uses only row minima, not
-- the four-threshold selector.
def oneDispatch (A : Audit.Matrix) (p : Round2.Priority) (n m : Nat) : List (Nat×Nat) :=
  if n=0 ∨ m=0 then [] else
  if m≤3 ∨ n≤2 then
    (List.range n).flatMap (fun i=>(Bridge.rowLoop (Bridge.smallWin A p m i) i 1).2)
  else (List.range n).filterMap fun i=>((Round2.minima A n m).out[i]?).map (fun j=>(i,j))

theorem rowLoop_count_any (w : Nat→Option Nat) (i k : Nat) :
    (Bridge.rowLoop w i k).2.length≤k := by
  induction k with
  | zero=>simp [Bridge.rowLoop]
  | succ k ih=>
    unfold Bridge.rowLoop
    dsimp only
    rw [List.length_append]
    have h: (if w k=(Bridge.rowLoop w i k).1 then [] else (w k).toList.map (fun j=>(i,j))).length≤1 := by
      split
      · simp
      · cases w k <;> simp
    omega

theorem one_dispatch_count (A : Audit.Matrix) (p : Round2.Priority) (n m : Nat) :
    (oneDispatch A p n m).length≤n := by
  unfold oneDispatch
  split
  · simp
  · split
    · rw [List.length_flatMap]
      have e:=map_sum_mono (List.range n) (fun i=>(Bridge.rowLoop (Bridge.smallWin A p m i) i 1).2.length)
        (fun _=>1) (fun i _=>rowLoop_count_any _ i 1)
      rw [sum_const,List.length_range,Nat.one_mul] at e
      exact e
    · exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

theorem four_dispatch_count (A : Audit.Matrix) (p : Round2.Priority) (n m : Nat) :
    (Bridge.dispatch A p n m).calls.length≤4*n := by
  unfold Bridge.dispatch
  split
  · simp
  · split
    · rw [List.length_flatMap]
      have e:=map_sum_mono (List.range n) (fun i=>(Bridge.rows A p m i).length) (fun _=>4)
        (fun i _=>rowLoop_count_any _ i _)
      rw [sum_const,List.length_range] at e
      exact e
    · exact four_count_unconditional A p n m

def ordinaryMatrix (pref : Int→Int) (r : CurveRun) (g : BatchGroup) : Audit.Matrix :=
  fun i j=>
    let v:=r.items[j]?.getD r.first
    let m:=groupLow g+i-v.shift
    let z:=max g.A (min m g.B)
    v.base+pref z+1099511627776*((z-m).natAbs:Int)

def ordinaryPriority (r : CurveRun) : Round2.Priority :=
  fun j=>(r.items[j]?.getD r.first).priority

def exactOrdinaryRule (pref : Int→Int) : SelectorRule :=
  fun r g=>if 5≤g.tag then
    (Bridge.dispatch (ordinaryMatrix pref r g) (ordinaryPriority r) (groupWidth g) r.items.length).calls
  else oneDispatch (ordinaryMatrix pref r g) (ordinaryPriority r) (groupWidth g) r.items.length

theorem exact_ordinary_bound (pref : Int→Int) : selectorBound (exactOrdinaryRule pref) := by
  intro r g
  unfold exactOrdinaryRule
  split
  · exact four_dispatch_count _ _ _ _
  · have h:=one_dispatch_count (ordinaryMatrix pref r g) (ordinaryPriority r) (groupWidth g) r.items.length
    omega

theorem exact_ordinary_one_count (pref : Int→Int) (r : CurveRun) (g : BatchGroup) (h:g.tag<5) :
    (exactOrdinaryRule pref r g).length≤groupWidth g := by
  unfold exactOrdinaryRule
  rw [if_neg (by omega : ¬5≤g.tag)]
  exact one_dispatch_count _ _ _ _

theorem ordinary_matrix_interior (pref : Int→Int) (r : CurveRun) (g : BatchGroup) (i j : Nat)
    (hj:j<r.items.length) (low:g.A≤groupLow g+i-r.items[j].shift)
    (high:groupLow g+i-r.items[j].shift≤g.B) :
    ordinaryMatrix pref r g i j=r.items[j].base+pref (groupLow g+i-r.items[j].shift) := by
  unfold ordinaryMatrix
  rw [List.getElem?_eq_getElem hj]
  simp only [Option.getD_some]
  rw [Int.min_eq_left high,Int.max_eq_right low]
  simp

def exactSiteStation (a : SiteArgs) (fs : List Label) :=
  siteStation a fs (exactOrdinaryRule a.pref)
def exactSiteGroups (a : SiteArgs) (fs : List Label) :=
  siteGroups a fs (exactOrdinaryRule a.pref)
def exactSiteAfter (a : SiteArgs) (fs : List Label) :=
  if a.r=0 then exactSiteStation a fs
  else corridorAfter (exactSiteStation a fs) a.r a.H a.endHoles a.endTasks a.fee a.tri (exactOrdinaryRule a.tri)

theorem exact_site_groups_ok (n : Nat) (a : SiteArgs) (fs : List Label)
    (ag:a.good n) (all:inputCap n a.P fs) :
    (exactSiteGroups a fs).ok n :=
  site_groups_ok n a fs (exactOrdinaryRule a.pref) ag all

theorem exact_site_after_good (n : Nat) (a : SiteArgs) (fs : List Label)
    (ag:a.good n) (all:inputCap n a.P fs) :
    DistinctKeys (exactSiteAfter a fs) ∧
      ∀ u∈exactSiteAfter a fs,Valid u.v ∧ key u.v≤(n:Int) ∧ u.v.b≤(n:Int) := by
  have st:=site_station_good n a fs (exactOrdinaryRule a.pref) ag all
  unfold exactSiteAfter
  split
  · exact ⟨st.1,fun u m=>⟨st.2.1 u m,(st.2.2.1 u m).1,(st.2.2.1 u m).2⟩⟩
  · exact corridor_after_valid (exactSiteStation a fs) a.r a.H a.endHoles a.endTasks n (a.P+a.J+3)
      a.fee a.tri (exactOrdinaryRule a.tri) st.2 ag.2.2.1 ag.2.2.2.2.2.2 ag.2.2.2.2.2.1

theorem exact_site_chain_bound (a : SiteArgs) (fs : List Label) :
    (exactSiteStation a fs).length≤40*fs.length+4*(exactSiteGroups a fs).rowBill :=
  site_chain_input_bound a fs (exactOrdinaryRule a.pref) (exact_ordinary_bound a.pref)

#print axioms rowLoop_count_any
#print axioms one_dispatch_count
#print axioms four_dispatch_count
#print axioms exact_ordinary_bound
#print axioms exact_ordinary_one_count
#print axioms ordinary_matrix_interior
#print axioms exact_site_groups_ok
#print axioms exact_site_after_good
#print axioms exact_site_chain_bound

open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan
open AFZeroSmall (LayerUnit layerRows)
theorem exact_source_site_cost_bound {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=P2775Temporal.Scan.rows T s A)
    (i : Nat) (hi:i<L.units.length) (fs : List Label)
    (all:inputCap T.vertices.length
       (sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle i).P fs)
    (cap:CostRange 0 (sourceCostLimit L i) fs) :
    CostRange 0 (sourceCostLimit L (i+1))
      (exactSiteAfter (sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle i) fs) := by
  let n:=T.vertices.length
  let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
  let st:=exactSiteStation a fs
  let maxst:=sourceCostLimit L i+4+(n:Int)*a.J+2*n
  have ag:a.good n:=source_site_good vs va L eq _ _ _ i hi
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
  have r_eq:a.r=L.units[i].corridor.length:=by simp [a,sourceSite,source_unit_at L i hi]
  have j_eq:a.J=L.units[i].station.side.length:=by simp [a,sourceSite,source_unit_at L i hi]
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


#print axioms exact_source_site_cost_bound

def exactStageRecord (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (i : Nat) (a : SiteArgs) (f q : List Label) : StageEvent :=
  let fs:=keptStage n xs wins i f q
  ⟨i,fs,exactSiteGroups a fs,exactSiteAfter a fs⟩

def runCausalExact (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (geometry : Ticket→TicketGeometry) :
    Nat→List SiteArgs→List Label→List Bridge.Write→List (StageEvent×List Label)
  | _,[],_,_=>[]
  | i,a::as,f,ws=>
    let q:=readInbox ws i
    let e:=exactStageRecord n xs wins i a f q
    let next:=computedWrites n xs [e] geometry
    (e,q)::runCausalExact n xs wins geometry (i+1) as e.out (ws++next)

set_option maxHeartbeats 1500000 in
theorem exact_causal_all_cost {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (i fuel : Nat) (range:i+fuel≤L.units.length)
    (f : List Label) (fc:trimCap T.vertices.length f) (cost:CostRange 0 (sourceCostLimit L i) f)
    (ws : List Bridge.Write) (wc:writesCap T.vertices.length ws) (wcost:WritesCost L ws) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
    let as:=(List.range' i fuel).map (sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle)
    ∀ p∈runCausalExact n xs wins geometry i as f ws,
      CostRange 0 (sourceCostLimit L p.1.index) p.1.kept ∧ (∀ v∈p.1.kept,Bridge.Word v.c) ∧
      p.1.groups.ok n ∧ trimCap n p.1.out ∧ (0<p.1.index→statesBound n p.1.groups.P p.1.kept) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
  let site:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle
  change ∀ p∈runCausalExact n xs wins geometry i ((List.range' i fuel).map site) f ws,
    CostRange 0 (sourceCostLimit L p.1.index) p.1.kept ∧ (∀ v∈p.1.kept,Bridge.Word v.c) ∧
      p.1.groups.ok n ∧ trimCap n p.1.out ∧ (0<p.1.index→statesBound n p.1.groups.P p.1.kept)
  have mass:=layout_mass_1000 vs va nmax L eq
  have len:wins.length=xs.length := by simp [wins,xs,layoutWins,window_length,layout_schedule_length]
  induction fuel generalizing i f ws with
  | zero=>simp [runCausalExact]
  | succ fuel ih=>
    have hi:i<L.units.length:=by omega
    have hidx:i<xs.length:=by rw [layout_schedule_length];exact hi
    let a:=site i
    let q:=readInbox ws i
    let ev:=exactStageRecord n xs wins i a f q
    let next:=computedWrites n xs [ev] geometry
    let rest:=runCausalExact n xs wins geometry (i+1) ((List.range' (i+1) fuel).map site) ev.out (ws++next)
    have qc:=read_inbox_cap n ws wc i
    have cq:=inbox_cost L ws wcost i
    have kv:trimCap n ev.kept := by
      intro v vm
      exact pre_stage_cap n i f q fc qc v (List.mem_filter.mp vm).1
    have kc:CostRange 0 (sourceCostLimit L i) ev.kept := kept_cost n i xs wins f q _ _ cost cq
    have kw:∀ v∈ev.kept,Bridge.Word v.c := fun v vm=>costlimit_word L mass i v.c (kc v vm)
    have p:=source_site_width n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i hi
    have ag:=source_site_good vs va L eq (trueStationPrefix L) (trueSiteFee L) trueTriangle i hi
    have kcap:=kept_stage_cap n xs wins i hidx len f q fc qc
    have kc0:inputCap n a.P ev.kept:=by rw [p];exact kcap
    have outCap:trimCap n ev.out:= (exact_site_after_good n a ev.kept ag kc0).2
    have outCost:CostRange 0 (sourceCostLimit L (i+1)) ev.out :=
      exact_source_site_cost_bound vs va nmax L eq i hi _ kc0 kc
    have new:=all_writes_cap (wins:=wins) (geometry:=geometry) ev kv kw
      (fun t tm=>geometry_from_slice_good n wins t (layoutSlice L t) (layout_slice_geom vs va nmax L eq t tm))
      (fun t _ j _ _=>layout_slice_capacity vs va L eq t j)
      (fun t _ d hd=>geometry_from_slice_last t (layoutSlice L t) d hd)
    have newCost:WritesCost L next:=stage_emits_cost vs va nmax L eq ev kv kc
    have wcNext:writesCap n (ws++next) := by
      intro w wm;rcases List.mem_append.mp wm with a|b
      · exact wc w a
      · exact new.1 w b
    have costNext:WritesCost L (ws++next) := by
      intro w wm;rcases List.mem_append.mp wm with a|b
      · exact wcost w a
      · exact newCost w b
    intro p pm
    rw [List.range'_succ,List.map_cons] at pm
    change p∈(ev,q)::rest at pm
    rcases List.mem_cons.mp pm with rfl|m
    · refine ⟨kc,kw,exact_site_groups_ok n a ev.kept ag kc0,outCap,?_⟩
      intro h
      change statesBound n a.P ev.kept
      rw [p]
      exact kept_stage_states n xs wins i h hidx len f q fc qc
    · exact ih (i+1) (by omega) ev.out outCap outCost (ws++next) wcNext costNext p m


#print axioms exact_causal_all_cost

end P2775Temporal.AFBridge