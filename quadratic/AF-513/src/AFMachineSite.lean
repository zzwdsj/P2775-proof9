import AFMachineOrdinary
namespace AFMachineSite
open AFMachineAudit AFMachineOrdinary AFMachineNumeric
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

def BatchSafe (pref:Int→Int) (mode:BatchMode) (holes tasks B:Nat) (fs:List CurveRecord) : Prop :=
  ∀ r∈actualRuns fs, ∀ i j:Nat, (hi:i<groupWidth (makeBatchGroup mode holes tasks B r)) → (hj:j<r.items.length) →
    let g:=makeBatchGroup mode holes tasks B r
    let c:=r.items[j]
    let m:=groupLow g+i-c.shift
    let z:=max g.A (min m g.B)
    Idx z ((B:Int)+1) ∧ I32 (c.base+pref z) ∧ I32 m ∧ I32 (z-m) ∧ I64 (ordinaryMatrix pref r g i j) ∧ -100000000≤ordinaryMatrix pref r g i j ∧ ordinaryMatrix pref r g i j≤14000000000000000

theorem source_site_curves_machine {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L) :
    let a:=sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index
    BatchSafe a.pref .debt a.midHoles a.midTasks a.J (siteDebt a e.kept) ∧
    BatchSafe a.pref .extra a.midHoles a.midTasks a.J (siteExtra a e.kept) ∧
    BatchSafe a.tri .release a.endHoles a.endTasks a.r (siteRelease a e.kept (exactOrdinaryRule a.pref)) := by
  let n:=T.vertices.length
  let i:=e.index
  let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle i
  have ih:i<L.units.length:=(exact_source_event_site G s A L e em).1
  have ag:=source_site_good vs va L eq (trueStationPrefix L) (trueSiteFee L) trueTriangle i ih
  change a.good n at ag
  have ctx:=source_event_ordinary G vs ns va ha nmax L eq e em
  have all:inputCap n a.P e.kept:=ctx.1.all
  have mass:=layout_mass_1000 vs va nmax L eq
  have p:=prefix_weight_cap L mass i
  have cost:CostRange 0 48000000 e.kept:=by
    intro v vm
    have h:=source_event_cost G vs ns va ha nmax L eq e em v vm
    change 0≤v.c ∧ v.c≤sourceCostLimit L i at h
    unfold sourceCostLimit at h;omega
  have hf:0≤a.h0 ∧ a.h0≤1:=⟨ag.1,ag.2.1⟩
  have midH:a.midHoles≤n:=ag.2.2.2.1
  have midT:a.midTasks≤n:=ag.2.2.2.2.1
  have endH:a.endHoles≤n:=ag.2.2.2.2.2.1
  have endT:a.endTasks≤n:=ag.2.2.2.2.2.2
  have J:a.J=L.units[i].station.side.length:=by simp [a,sourceSite,source_unit_at L i ih]
  have rr:a.r=L.units[i].corridor.length:=by simp [a,sourceSite,source_unit_at L i ih]
  have lengths:=source_unit_len_bound vs va L eq i ih
  have jc:a.J≤1000:=by rw [J];omega
  have rc:a.r≤1000:=by rw [rr];omega
  have mult:(n:Int)*a.J≤1000000:=by
    have w:=bounded_mul (show 0≤(n:Int) ∧ (n:Int)≤1000 by omega) (show 0≤(a.J:Int) ∧ (a.J:Int)≤1000 by omega)
    omega
  have pref:∀ t,0≤t→t≤(a.J:Int)→0≤a.pref t ∧ a.pref t≤(n:Int)*a.J:=by
    intro t lo hi
    change t≤(a.J:Int) at hi
    rw [J] at hi ⊢
    exact station_prefix_range L eq i ih t lo hi
  have pr:∀ t,0≤t→t≤(a.J:Int)→0≤a.pref t ∧ a.pref t≤2000000:=by intro t lo hi;have p:=pref t lo hi;omega
  have mh:a.midHoles≤1000:=by omega
  have mt:a.midTasks≤1000:=by omega
  have eh:a.endHoles≤1000:=by omega
  have et:a.endTasks≤1000:=by omega
  change BatchSafe a.pref .debt a.midHoles a.midTasks a.J (siteDebt a e.kept) ∧
    BatchSafe a.pref .extra a.midHoles a.midTasks a.J (siteExtra a e.kept) ∧
    BatchSafe a.tri .release a.endHoles a.endTasks a.r (siteRelease a e.kept (exactOrdinaryRule a.pref))
  constructor
  · intro r rm i j hi hj
    have safe:∀ c∈siteDebt a e.kept,CurveSafe c:=debt_curve_safe n a.P a.J a.midHoles a.midTasks a.h0 e.kept nmax all cost hf midT
    have d:=debt_domain a.h0 a.J a.midHoles a.midTasks r rm
    exact (probe_word a.pref .debt a.midHoles a.midTasks a.J mh mt jc _ safe r rm d pr i j hi hj)
  constructor
  · intro r rm i j hi hj
    have safe:∀ c∈siteExtra a e.kept,CurveSafe c:=extra_curve_safe n a.P a.J a.midTasks a.h0 e.kept nmax all cost hf midT
    have d:=extra_domain a.h0 a.J a.midHoles a.midTasks r rm
    exact (probe_word a.pref .extra a.midHoles a.midTasks a.J mh mt jc _ safe r rm d pr i j hi hj)
  · let st:=siteStation a e.kept (exactOrdinaryRule a.pref)
    have cs:CostRange 0 (48000000+4+(n:Int)*a.J+2*n) st:=
      station_after_cost_bound e.kept a.h0 a.J a.midHoles a.midTasks n a.P a.pref (exactOrdinaryRule a.pref) all hf midT midH 0 48000000 cost pref
    have sb:=site_station_good n a e.kept (exactOrdinaryRule a.pref) ag all
    have ca:inputCap n (a.P+a.J+3) st:=⟨sb.2.1,sb.2.2.1,sb.2.2.2⟩
    have fees:∀ v∈st,0≤a.fee v ∧ a.fee v≤60000000:=by
      intro v vm
      have vc:=cs v vm
      have bound:=ca.2.1 v vm
      have y:=actual_chain_fee_bound n v (L.units[i].corridor.map Layer.realHole) (ca.1 v vm) bound.1 bound.2 (by simpa using lengths.2)
      change v.c≤actualChainFee v (L.units[i].corridor.map Layer.realHole) ∧ _≤v.c+3*(n:Int)*((L.units[i].corridor.map Layer.realHole).length:Int) at y
      rw [List.length_map] at y
      have f:a.fee v=actualChainFee v (L.units[i].corridor.map Layer.realHole):=by simp [a,sourceSite,trueSiteFee,source_unit_at L i ih]
      rw [f]
      have mul:=bounded_mul (show 0≤(n:Int) ∧ (n:Int)≤1000 by omega) (show 0≤(L.units[i].corridor.length:Int) ∧ (L.units[i].corridor.length:Int)≤1000 by omega)
      rw [Int.mul_assoc] at y
      omega
    have tr:∀ t,0≤t→t≤(a.r:Int)→0≤a.tri t ∧ a.tri t≤2000000:=by
      intro t lo up
      have e:=triangle t (by omega)
      change 0≤t*(t+1)/2 ∧ t*(t+1)/2≤2000000
      omega
    intro r rm ii j hi hj
    unfold siteRelease at rm
    split at rm
    · simp [actualRuns,sortedCurves,radixLex,groupRuns] at rm
    · have safe:∀ c∈releaseCurves st a.r a.H a.endHoles a.endTasks a.fee,CurveSafe c:=
        release_curve_safe n (a.P+a.J+3) a.r a.H a.endHoles a.endTasks st a.fee nmax ca endH endT ag.2.2.1 fees
      have d:=release_group_A_bound st a.r a.H a.endHoles a.endTasks a.fee r rm
      exact (probe_word a.tri .release a.endHoles a.endTasks a.r eh et rc _ safe r rm d tr ii j hi hj)

#print axioms source_site_curves_machine
end AFMachineSite
