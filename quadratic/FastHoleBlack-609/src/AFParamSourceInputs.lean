import AFParamBranches
namespace AFParamSourceInputs
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (layerRows LayerUnit)
open AFPhysicalCorridor AFOrdinaryPhysical AFOrdinaryComplete AFSparse AFSparseSource AFSparseKernel AFReadyDispatch
open AFPricePhysical AFMainLocal
abbrev Label:=P2775Temporal.AFBridge.Label

set_option maxHeartbeats 1000000 in
theorem source_ordinary_inputs {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (C B:Nat) (hc:C≤T.vertices.length) (cc:OptimalCappedBudget.cap G W≤C)
    (opt:TeachingOptFilter.Opt T W B)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T W.robot W.holes)
    (i:Nat) (hi:i<L.units.length) (fs:List Label)
    (physical:∀ v∈fs,RealEntry T W.robot W.holes (AFZeroSmall.beforeAt L.leading L.units i) (asEntry v))
    (all:inputCap C (AFParameterGeometry.site T.vertices.length C L i).P fs)
    (cost:CostRange 0 (sourceCostLimit L i) fs) :
    let n:=T.vertices.length
    let a:=AFParameterGeometry.site n C L i
    let u:=L.units[i]
    let rest:=L.units.drop (i+1)
    AFParamDispatch.UnitInputs u rest L.terminal fs C a.P slope ((B:Int)-T.dep W.robot) ∧
      exactSiteAfter a fs=AFParamDispatch.unitDo C u rest L.terminal fs slope := by
  let n:=T.vertices.length
  let a:=AFParameterGeometry.site n C L i
  let u:=L.units[i]
  let rest:=L.units.drop (i+1)
  let tail:=layerRows rest++[L.terminal]
  have agc:a.good C:=AFParameterGeometry.site_good vs va L eq C i hi
  have ag:a.good n:=⟨agc.1,agc.2.1,agc.2.2.1,
    Nat.le_trans agc.2.2.2.1 hc,Nat.le_trans agc.2.2.2.2.1 hc,
    Nat.le_trans agc.2.2.2.2.2.1 hc,Nat.le_trans agc.2.2.2.2.2.2 hc⟩
  have allN:inputCap n a.P fs:=⟨all.1,fun v vm=>by obtain ⟨k,b⟩:=all.2.1 v vm;exact ⟨by omega,by omega⟩,all.2.2⟩
  obtain ⟨J,r,H0,h0,mh,mt,eh,et,pref,fee0,tri0⟩:=source_unit_fields vs va L eq i hi
  -- Only the four capacities and siteWidth are changed in the parameterized site.
  change a.J=u.station.side.length at J
  change a.r=u.corridor.length at r
  change a.H=H u.corridor at H0
  change a.h0=(u.station.realHole.toNat:Int) at h0
  have mh':a.midHoles=min C (midH u.corridor tail):=congrArg (min C) mh
  have mt':a.midTasks=min C (midT u.corridor tail):=congrArg (min C) mt
  have eh':a.endHoles=min C (endH tail):=congrArg (min C) eh
  have et':a.endTasks=min C (endT tail):=congrArg (min C) et
  change a.pref=prefixFee u.station at pref
  change a.fee=chainFee u.corridor at fee0
  change a.tri=AFPhysicalCorridor.tri at tri0
  have lm:=source_unit_len_bound vs va L eq i hi
  have len:u.station.side.length≤1000:=Nat.le_trans lm.1 nmax
  have cr:u.corridor.length≤n:=lm.2
  have rowmem:=source_unit_row_mem L u (List.getElem_mem hi)
  rw [eq] at rowmem
  have depth:∀ d∈u.station.side,d≤1000:=fun d dm=>Nat.le_trans (source_row_depth_bound u.station rowmem d dm) nmax
  have sorted:=source_station_sorted vs va L eq i hi
  have mass:=layout_mass_1000 vs va nmax L eq
  have Rbound:sourceCostLimit L i≤48000000:=by
    have e:=prefix_weight_cap L mass i
    unfold sourceCostLimit
    omega
  have cap:CostRange 0 1000000000 fs:=by intro v vm;have e:=cost v vm;omega
  have ker:=station_kernels_source u.station fs (min C (midH u.corridor tail)) (min C (midT u.corridor tail)) sorted len depth cap
  let st:=stationDo u.station fs (min C (midH u.corridor tail)) (min C (midT u.corridor tail)) slope
  have st_eq:exactSiteStation a fs=st:=by
    unfold exactSiteStation siteStation
    rw [h0,J,mh',mt',pref]
    exact station_selector_match u.station fs _ _ ker
  have sb:=site_station_good n a fs (exactOrdinaryRule a.pref) ag allN
  change DistinctKeys (exactSiteStation a fs) ∧
    (∀ v∈exactSiteStation a fs,Valid v.v) ∧
    (∀ v∈exactSiteStation a fs,key v.v≤(n:Int) ∧ v.v.b≤(n:Int)) ∧
    (∀ v∈exactSiteStation a fs,key v.v≤((a.P+a.J+3:Nat):Int) ∨ v.v.b≤((a.P+a.J+3:Nat):Int)) at sb
  have prefBound:∀ m,0≤m→m≤(a.J:Int)→0≤a.pref m∧a.pref m≤(n:Int)*a.J:=by
    intro m lo hi'
    rw [J] at hi' ⊢
    exact station_prefix_range L eq i hi m lo hi'
  have st_cost:=station_after_cost_bound fs a.h0 a.J a.midHoles a.midTasks n a.P a.pref (exactOrdinaryRule a.pref) allN
    ⟨ag.1,ag.2.1⟩ ag.2.2.2.2.1 ag.2.2.2.1 0 (sourceCostLimit L i) cost prefBound
  change CostRange 0 (sourceCostLimit L i+4+(n:Int)*a.J+2*n) (exactSiteStation a fs) at st_cost
  rw [st_eq] at st_cost sb
  have chaincap:∀ v∈st,0≤chainFee u.corridor v∧chainFee u.corridor v≤2000000000:=by
    intro v vm
    have c:=st_cost v vm
    have k:=sb.2.1 v vm
    have b:=sb.2.2.1 v vm
    have z:=actual_chain_fee_bound n v (u.corridor.map Layer.realHole) k b.1 b.2 (by simpa using cr)
    change v.c≤chainFee u.corridor v∧chainFee u.corridor v≤v.c+3*(n:Int)*(u.corridor.map Layer.realHole).length at z
    rw [List.length_map] at z
    have jcap:a.J≤1000:=by rwa [J]
    have rr:u.corridor.length≤1000:=Nat.le_trans cr nmax
    have p:(n:Int)*a.J≤1000000:=by
      have z:=Nat.mul_le_mul nmax jcap
      change (n*a.J:Nat)≤1000000 at z
      have c:Int.ofNat (n*a.J)≤Int.ofNat 1000000:=Int.ofNat_le.mpr z
      change ((n*a.J:Nat):Int)≤(1000000:Int) at c
      rw [Int.natCast_mul] at c
      exact c
    have q:(n:Int)*u.corridor.length≤1000000:=by
      have z:=Nat.mul_le_mul nmax rr
      change (n*u.corridor.length:Nat)≤1000000 at z
      have c:Int.ofNat (n*u.corridor.length)≤Int.ofNat 1000000:=Int.ofNat_le.mpr z
      change ((n*u.corridor.length:Nat):Int)≤(1000000:Int) at c
      rw [Int.natCast_mul] at c
      exact c
    have nc:(n:Int)≤1000:=Int.ofNat_le.mpr nmax
    have mul:3*(n:Int)*u.corridor.length=3*((n:Int)*u.corridor.length):=Int.mul_assoc _ _ _
    rw [mul] at z
    omega
  have cker:=release_kernels_source u.corridor st (min C (endH tail)) (min C (endT tail)) (Nat.le_trans cr nmax) sb.2.1 chaincap
  have units:∀ x∈u::rest,x.real:=by
    intro x xm
    rcases List.mem_cons.mp xm with rfl|xm
    · exact L.unitsReal u (List.getElem_mem hi)
    · exact L.unitsReal x (List.mem_of_mem_drop xm)
  have sh:AFZeroSmall.beforeAt L.leading L.units i++(u.rows++layerRows rest++[L.terminal])=Scan.rows T W.robot W.holes:=by
    rw [←AFStageOrdinaryCover.actual_unit_rows L i hi]
    exact (AFZeroSmall.cut_partition L.leading L.units L.terminal i).trans (by simpa [AFSourceLayout.rows_eq] using eq)
  have ctx:=AFParamUnitSource.make_context G vs ns va ha opt cc sh all units L.terminalTrue physical ker cker
  refine ⟨ctx,?_⟩
  · change exactSiteAfter a fs=AFParamStation.paramDo C u.station u.corridor tail fs slope
    unfold exactSiteAfter AFParamStation.paramDo
    dsimp only
    rw [st_eq,r]
    change (if u.corridor.length=0 then st else _)=(if u.corridor.isEmpty then st else _)
    by_cases h:u.corridor=[]
    · simp [h]
    · have len:u.corridor.length≠0:=by intro e;exact h (List.length_eq_zero_iff.mp e)
      have emp:u.corridor.isEmpty=false:=by cases eq:u.corridor <;> simp_all
      rw [if_neg len]
      simp only [emp,Bool.false_eq_true,if_false]
      rw [H0,eh',et',fee0,tri0]
      exact corridor_selector_match u.corridor st _ _ cker


#print axioms source_ordinary_inputs
end AFParamSourceInputs

