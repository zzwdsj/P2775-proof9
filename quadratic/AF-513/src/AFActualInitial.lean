import AFSourceUnitInputs
import AFSparseCorridor
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Temporal.Scan
open AFZeroSmall (LayerUnit layerRows beforeAt afterAt)
open AFPhysicalCorridor AFOrdinaryPhysical AFOrdinaryComplete AFSparse AFSparseSource AFSparseKernel AFReadyDispatch AFSparseCorridor
open AFPricePhysical AFMainLocal AFOrdinaryShort

theorem leading_ord (L:AFSourceLayout.Layout) : ∀ r∈L.leading,AFKernelBridge.Ordinary r := by
  intro r m
  have p:=L.leadPlain r m
  exact ⟨p.1,p.2.2,p.2.1⟩

theorem leading_length_bound {T:RootedTree} {s:Nat} {A:Holes} (vs:T.valid s)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    L.leading.length≤T.vertices.length := by
  have sub:L.leading.Sublist (Scan.rows T s A):=by
    rw [←eq,AFSourceLayout.rows_eq]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  have e:=sub.length_le
  simp [Scan.rows] at e
  exact Nat.le_trans e (depth_size vs)

theorem leading_next (L:AFSourceLayout.Layout) :
    (∃ r rs,sourceRemaining L.units L.terminal 0=r::rs∧P2775Temporal.AFBridge.Station r)∨
    ∃ r,sourceRemaining L.units L.terminal 0=[r]∧r.terminal=true := by
  cases eq:L.units with
  | nil=>exact .inr ⟨L.terminal,by simp [sourceRemaining,eq,layerRows],L.terminalTrue⟩
  | cons u us=>
    have real:=L.unitsReal u (by simp [eq])
    exact .inl ⟨u.station,u.corridor++layerRows us++[L.terminal],by simp [sourceRemaining,eq,layerRows,LayerUnit.rows,List.append_assoc],unit_sta real⟩

theorem leading_actual_match {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    let fs:=wholeFastLabels G s A
    let n:=T.vertices.length
    inputCap n n fs ∧
    (∀ q∈actualRuns (releaseCurves fs L.leading.length (H L.leading)
       (sourceLeadHoles L) (sourceLeadTasks L) (chainFee L.leading)),
       RowKernel AFPhysicalCorridor.tri slope q
         (makeBatchGroup .release (sourceLeadHoles L) (sourceLeadTasks L) L.leading.length q)) ∧
    exactSourceInit G s A L=(if L.leading.length=0 then fs else chainDo L.leading fs (sourceLeadHoles L) (sourceLeadTasks L) slope) := by
  let fs:=wholeFastLabels G s A
  let n:=T.vertices.length
  have fc:=first_e_cap G vs va
  have all:inputCap n n fs:=⟨fun v vm=>(fc v vm).1,fun v vm=>(fc v vm).2,fun v vm=>Or.inl (fc v vm).2.1⟩
  have cost:=whole_fast_cost G vs ns va ha
  have c:CostRange 0 40000000 fs:=by
    intro v vm
    have q:=cost v vm
    have b:=Nat.mul_le_mul nmax nmax
    omega
  have rc:=leading_length_bound vs L eq
  have e: (n:Int)*L.leading.length≤1000000 := by
    have q:=Nat.mul_le_mul nmax (Nat.le_trans rc nmax)
    exact Int.ofNat_le.mpr q
  have cl:∀ v∈fs,0≤chainFee L.leading v∧chainFee L.leading v≤2000000000 := by
    intro v vm
    have q:=c v vm
    have cc:=fc v vm
    have f:=actual_chain_fee_bound n v (L.leading.map Layer.realHole) cc.1 cc.2.1 cc.2.2 (by simpa using rc)
    rw [List.length_map] at f
    change v.c≤chainFee L.leading v∧chainFee L.leading v≤v.c+3*(n:Int)*L.leading.length at f
    rw [Int.mul_assoc] at f
    omega
  have ker:=release_kernels_source L.leading fs (sourceLeadHoles L) (sourceLeadTasks L) (Nat.le_trans rc nmax) all.1 cl
  refine ⟨all,ker,?_⟩
  unfold exactSourceInit initialAfter
  by_cases z:L.leading.length=0
  · simp [z]
  · rw [if_neg z,if_neg z,←countTrue_layers]
    change corridorAfter fs L.leading.length (H L.leading) (sourceLeadHoles L) (sourceLeadTasks L) (chainFee L.leading)
      AFPhysicalCorridor.tri (exactOrdinaryRule AFPhysicalCorridor.tri)=_
    exact corridor_selector_match L.leading fs _ _ ker

theorem initial_real {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    ∀ v∈exactSourceInit G s A L,RealEntry T s A L.leading (asEntry v) := by
  obtain ⟨all,ker,matchEq⟩:=leading_actual_match G vs ns va ha nmax L eq
  have hc:=source_lead_bounds vs va L eq
  intro v vm
  rw [matchEq] at vm
  by_cases z:L.leading.length=0
  · rw [if_pos z] at vm
    rw [List.length_eq_zero_iff.mp z]
    exact fast_seed_real G vs ns va ha vm
  · rw [if_neg z] at vm
    have h:=corridor_after_real (T:=T) (s:=s) (A:=A) (pre:=[]) (rs:=L.leading) (wholeFastLabels G s A)
      (sourceLeadHoles L) (sourceLeadTasks L) T.vertices.length T.vertices.length (actual AFPhysicalCorridor.tri slope)
      all hc.2.1 hc.2.2 (leading_ord L) (fun w wm=>fast_seed_real G vs ns va ha wm) v vm
    simpa using h

theorem initial_complete {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (sol:SolvesWithin T ⟨s,A⟩ B) :
    ∃ v∈exactSourceInit G s A L,∃ c,GreedyRun v.v (afterAt L.units L.terminal 0) c ∧ v.c+c+T.dep s≤B := by
  obtain ⟨v,vm,c,g,hcost⟩:=(solves_whole_fast_entry (W:=⟨s,A⟩) G vs ns va ha B).mp sol
  change v.c+c+T.dep s≤B at hcost
  obtain ⟨all,ker,matchEq⟩:=leading_actual_match G vs ns va ha nmax L eq
  have hc:=source_lead_bounds vs va L eq
  have rowsEq:Scan.rows T s A=L.leading++afterAt L.units L.terminal 0:=by
    rw [←eq,AFSourceLayout.rows_eq]
    simp [afterAt]
  rw [matchEq]
  by_cases z:L.leading.length=0
  · rw [if_pos z]
    change GreedyRun v.v (Scan.rows T s A) c at g
    rw [rowsEq,List.length_eq_zero_iff.mp z,List.nil_append] at g
    exact ⟨v,vm,c,g,hcost⟩
  · rw [if_neg z]
    change GreedyRun v.v (Scan.rows T s A) c at g
    rw [rowsEq] at g
    have e:=corridor_optimum_forward L.leading (afterAt L.units L.terminal 0) (wholeFastLabels G s A)
      T.vertices.length T.vertices.length slope all (sourceLeadHoles L) (sourceLeadTasks L) rfl rfl hc.2.1 hc.2.2 ker (leading_ord L)
      (leading_next L) vm g
    obtain ⟨w,wm,d,gr,fee⟩:=e
    exact ⟨w,wm,d,gr,by omega⟩

theorem initial_real_and_budget {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    SolvesWithin T ⟨s,A⟩ B ↔
      ∃ v∈exactSourceInit G s A L,∃ c,Run v.v (afterAt L.units L.terminal 0) c ∧ v.c+c+T.dep s≤B := by
  constructor
  · intro h
    obtain ⟨v,vm,c,g,cost⟩:=initial_complete G vs ns va ha nmax L eq h
    exact ⟨v,vm,c,greedy_sound g,cost⟩
  · rintro ⟨v,vm,c,g,cost⟩
    have rowsEq:Scan.rows T s A=L.leading++afterAt L.units L.terminal 0:=by
      rw [←eq,AFSourceLayout.rows_eq]
      simp [afterAt]
    obtain ⟨N,h,le⟩:=physical_from_real_entry vs ns va ha rowsEq (initial_real G vs ns va ha nmax L eq v vm) g
    change (N:Int)≤v.c+c+T.dep s at le
    exact AFMain.solve_weaken h (by omega)

#print axioms leading_ord
#print axioms leading_length_bound
#print axioms leading_next
#print axioms leading_actual_match
#print axioms initial_real
#print axioms initial_complete
#print axioms initial_real_and_budget
end P2775Temporal.AFBridge