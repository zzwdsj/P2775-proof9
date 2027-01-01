import AFMachineActual
import AFMachineNumeric
namespace AFMachineOrdinary
open AFMachineAudit AFMachineNumeric
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

def CurveSafe (c:CurveRecord):Prop :=
  0≤c.base ∧ c.base≤60000000 ∧ -3000≤c.shift ∧ c.shift≤3000 ∧ c.fixed≤1000 ∧ c.tag<9

theorem debt_curve_safe (n P J holes tasks:Nat) (h0:Int) (fs:List AFBridge.Label)
    (ncap:n≤1000) (all:inputCap n P fs) (cost:CostRange 0 48000000 fs)
    (hb:0≤h0 ∧ h0≤1) (tn:tasks≤n) (c:CurveRecord)
    (m:c∈stationDebtCurves fs h0 J holes tasks):CurveSafe c:=by
  have fee:=debt_curves_cost h0 J holes tasks 0 48000000 cost c m
  obtain ⟨v,vm,cm⟩:=List.mem_flatMap.mp m
  obtain ⟨⟨z,y⟩,pm,eq⟩:=List.mem_filterMap.mp cm
  have a:=station_debt_one_facts v h0 z y J holes tasks n P (all.1 v vm) (all.2.1 v vm).2 (all.2.1 v vm).1 (all.2.2 v vm) hb pm tn c eq
  unfold CurveSafe;omega

theorem extra_curve_safe (n P J tasks:Nat) (h0:Int) (fs:List AFBridge.Label)
    (ncap:n≤1000) (all:inputCap n P fs) (cost:CostRange 0 48000000 fs)
    (hb:0≤h0 ∧ h0≤1) (tn:tasks≤n) (c:CurveRecord)
    (m:c∈stationExtraCurves fs h0 J tasks):CurveSafe c:=by
  have fee:=extra_curves_cost h0 J tasks 0 48000000 cost c m
  obtain ⟨v,vm,cm⟩:=List.mem_flatMap.mp m
  obtain ⟨⟨z,y⟩,pm,eq⟩:=List.mem_filterMap.mp cm
  have a:=station_extra_one_facts v h0 z y J tasks n (all.1 v vm) (all.2.1 v vm).2 (all.2.1 v vm).1 hb pm tn c eq
  unfold CurveSafe;omega

theorem release_curve_safe (n P r H holes tasks:Nat) (fs:List AFBridge.Label) (fee:AFBridge.Label→Int)
    (ncap:n≤1000) (all:inputCap n P fs) (hn:holes≤n) (tn:tasks≤n) (HR:H≤r)
    (cost:∀ v∈fs,0≤fee v ∧ fee v≤60000000)
    (c:CurveRecord) (m:c∈releaseCurves fs r H holes tasks fee):CurveSafe c:=by
  have facts:=release_curves_facts fs r H holes tasks n P fee all HR hn tn c m
  obtain ⟨v,vm,eq⟩:=List.mem_filterMap.mp m
  have base:=cost v vm
  unfold releaseCurveOne at eq
  dsimp only at eq
  split at eq
  · have e:=Option.some.inj eq
    have h:c.base=fee v:=by rw [←e]
    unfold CurveSafe;omega
  · contradiction

theorem probe_word (pref:Int→Int) (mode:BatchMode) (holes tasks B:Nat)
    (hcap:holes≤1000) (tcap:tasks≤1000) (Bcap:B≤1000)
    (fs:List CurveRecord) (safe:∀ c∈fs,CurveSafe c)
    (r:CurveRun) (rm:r∈actualRuns fs)
    (Aok:0≤(makeBatchGroup mode holes tasks B r).A ∧ (makeBatchGroup mode holes tasks B r).A≤B)
    (pr:∀ t,0≤t→t≤(B:Int)→0≤pref t ∧ pref t≤2000000)
    (i j:Nat) (hi:i<groupWidth (makeBatchGroup mode holes tasks B r)) (hj:j<r.items.length):
    let g:=makeBatchGroup mode holes tasks B r
    let c:=r.items[j]
    let m:=groupLow g+i-c.shift
    let z:=max g.A (min m g.B)
    Idx z ((B:Int)+1) ∧ I32 (c.base+pref z) ∧ I32 m ∧ I32 (z-m) ∧
      I64 (ordinaryMatrix pref r g i j) ∧ -100000000≤ordinaryMatrix pref r g i j ∧ ordinaryMatrix pref r g i j≤14000000000000000 := by
  let g:=makeBatchGroup mode holes tasks B r
  let c:=r.items[j]
  let x:=groupLow g+i
  have hc:=safe c (run_item_source fs r rm c (List.getElem_mem hj))
  unfold CurveSafe at hc
  have Al:0≤g.A ∧ g.A≤B:=Aok
  have B_eq:g.B=(B:Int):=rfl
  have gr:-(1000:Int)≤g.low ∧ g.high≤1000:=by
    cases mode <;> simp [g,makeBatchGroup] <;> omega
  have hi':i<groupWidth g:=hi
  unfold groupWidth denseWidth at hi'
  have xl:g.low≤x:=by unfold x groupLow;omega
  have xh:x≤g.high:=by unfold x groupLow;omega
  let m:=x-c.shift
  let z:=max g.A (min m g.B)
  have zcap:0≤z ∧ z≤B:=by unfold z;omega
  have pv:=pr z zcap.1 zcap.2
  have mm:-4000≤m ∧ m≤4000:=by unfold m;omega
  have ab:(z-m).natAbs≤5000:=by omega
  have value:ordinaryMatrix pref r g i j=c.base+pref z+1099511627776*((z-m).natAbs:Int):=by
    unfold ordinaryMatrix
    rw [List.getElem?_eq_getElem hj]
    rfl
  change Idx z ((B:Int)+1) ∧ I32 (c.base+pref z) ∧ I32 m ∧ I32 (z-m) ∧ I64 (ordinaryMatrix pref r g i j) ∧ -100000000≤ordinaryMatrix pref r g i j ∧ ordinaryMatrix pref r g i j≤14000000000000000
  rw [value]
  unfold Idx I32 I64
  omega

theorem debt_domain {fs:List AFBridge.Label} (h0:Int) (J holes tasks:Nat)
    (r:CurveRun) (rm:r∈actualRuns (stationDebtCurves fs h0 J holes tasks)) :
    0≤(makeBatchGroup .debt holes tasks J r).A ∧ (makeBatchGroup .debt holes tasks J r).A≤J:=by
  have p:=run_item_source _ r rm r.first (by simp [CurveRun.items])
  obtain ⟨v,vm,cm⟩:=List.mem_flatMap.mp p
  obtain ⟨⟨z,y⟩,pm,eq⟩:=List.mem_filterMap.mp cm
  unfold stationDebtOne at eq
  dsimp only at eq
  split at eq
  · rename_i h
    change 0≤(1:Int) ∧ (1:Int)≤J
    have:=h.1
    omega
  · contradiction

theorem extra_domain {fs:List AFBridge.Label} (h0:Int) (J holes tasks:Nat)
    (r:CurveRun) (rm:r∈actualRuns (stationExtraCurves fs h0 J tasks)) :
    0≤(makeBatchGroup .extra holes tasks J r).A ∧ (makeBatchGroup .extra holes tasks J r).A≤J:=by
  have p:=run_item_source _ r rm r.first (by simp [CurveRun.items])
  obtain ⟨v,vm,cm⟩:=List.mem_flatMap.mp p
  obtain ⟨⟨z,y⟩,pm,eq⟩:=List.mem_filterMap.mp cm
  unfold stationExtraOne at eq
  dsimp only at eq
  split at eq
  · rename_i h
    change 0≤(1:Int) ∧ (1:Int)≤J
    have:=h.1
    omega
  · contradiction

#print axioms debt_curve_safe
#print axioms extra_curve_safe
#print axioms release_curve_safe
#print axioms probe_word
#print axioms debt_domain
#print axioms extra_domain
end AFMachineOrdinary
