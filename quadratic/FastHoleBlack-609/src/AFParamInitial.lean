import AFParamCorridor
namespace AFParamInitial
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged
open AFSparse AFSparseSource AFSparseKernel AFPhysicalCorridor AFOrdinaryPhysical AFKernelBridge AFSparseCorridor
open AFMainLocal AFPrice AFPricePhysical
open AFZeroSmall (beforeAt afterAt)
open AFParamReady
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem capped_match {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length):
    let fs:=AFParameterStart.entries G s A C
    inputCap C C fs ∧
    (∀ q∈actualRuns (releaseCurves fs L.leading.length (H L.leading)
       (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) (chainFee L.leading)),
       RowKernel AFPhysicalCorridor.tri slope q
         (makeBatchGroup .release (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) L.leading.length q)) ∧
    AFParameterStart.init G s A C L=(if L.leading.length=0 then fs else
      corridorAfter fs L.leading.length (H L.leading) (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L))
        (chainFee L.leading) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri slope)) := by
  let fs:=AFParameterStart.entries G s A C
  let n:=T.vertices.length
  have fc:=AFParameterStart.entries_sub G s A C
  have all:inputCap C C fs:=⟨fun v vm=>(fc v vm).2.1,fun v vm=>(fc v vm).2.2,fun v vm=>Or.inl (fc v vm).2.2.1⟩
  have cost:=whole_fast_cost G vs ns va ha
  have rc:=leading_length_bound vs L eq
  have e: (n:Int)*L.leading.length≤1000000 := by
    have q:=Nat.mul_le_mul nmax (Nat.le_trans rc nmax)
    exact Int.ofNat_le.mpr q
  have cl:∀ v∈fs,0≤chainFee L.leading v∧chainFee L.leading v≤2000000000 := by
    intro v vm
    have q:=cost v (fc v vm).1
    have cc:Valid v.v ∧ key v.v≤(n:Int) ∧ v.v.b≤(n:Int):=by
      have :=(fc v vm).2
      exact ⟨this.1,by omega,by omega⟩
    have f:=actual_chain_fee_bound n v (L.leading.map Layer.realHole) cc.1 cc.2.1 cc.2.2 (by simpa using rc)
    rw [List.length_map] at f
    change v.c≤chainFee L.leading v∧chainFee L.leading v≤v.c+3*(n:Int)*L.leading.length at f
    rw [Int.mul_assoc] at f
    have b:=Nat.mul_le_mul nmax nmax
    omega
  have ker:=release_kernels_source L.leading fs (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) (Nat.le_trans rc nmax) all.1 cl
  refine ⟨all,ker,?_⟩
  unfold AFParameterStart.init initialAfter
  by_cases z:L.leading.length=0
  · simp [z]
  · rw [if_neg z,if_neg z,←countTrue_layers]
    change corridorAfter fs L.leading.length (H L.leading) _ _ (chainFee L.leading)
      AFPhysicalCorridor.tri (exactOrdinaryRule AFPhysicalCorridor.tri)=_
    -- exact selector and actual audited row kernel have identical picks.
    have h:=corridor_selector_match L.leading fs (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) ker
    exact h

theorem init_real {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (hc:C≤T.vertices.length):
    ∀ v∈AFParameterStart.init G s A C L,RealEntry T s A L.leading (asEntry v):=by
  obtain ⟨all,ker,matchEq⟩:=capped_match G vs ns va ha nmax L eq C hc
  have re:∀ v∈AFParameterStart.entries G s A C,RealEntry T s A [] (asEntry v):=by
    intro v vm
    exact fast_seed_real G vs ns va ha (AFParameterStart.entries_sub G s A C v vm).1
  intro v vm
  rw [matchEq] at vm
  by_cases z:L.leading.length=0
  · rw [if_pos z] at vm
    rw [List.length_eq_zero_iff.mp z]
    exact re v vm
  · rw [if_neg z] at vm
    exact corridor_after_real _ _ _ C C _ all (Nat.min_le_left _ _) (Nat.min_le_left _ _) (leading_ord L) re v vm

theorem init_complete {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T W.robot W.holes)
    (C B:Nat) (hc:C≤T.vertices.length) (cc:OptimalCappedBudget.cap G W≤C)
    (sol:SolvesWithin T W B) (opt:TeachingOptFilter.Opt T W B):
    ∃ v∈AFParameterStart.init G W.robot W.holes C L, paramReady T W.robot W.holes L C B 0 (asEntry v):=by
  obtain ⟨v,vm,c,g,hcost⟩:=(solves_whole_fast_entry (W:=W) G vs ns va ha B).mp sol
  have real:=fast_seed_real G vs ns va ha vm
  have cap:=AFUniversalResult.real_entry_optimal_cap G vs ns va ha (by simp) real (greedy_sound g) hcost opt
  have vv:=real_entry_valid real
  have ecap:=first_e_cap G vs va v vm
  obtain ⟨a,l,b,ve⟩ : ∃ a l b:Nat, v=Label.mk ⟨a,l,b⟩ v.c := by
    have hv:Valid v.v:=ecap.1
    unfold Valid at hv
    refine ⟨v.v.a.toNat,v.v.l.toNat,v.v.b.toNat,?_⟩
    cases v with
    | mk s c =>
      cases s
      simp_all <;> omega
  have vmm:v∈AFParameterStart.entries G W.robot W.holes C := by
    rw [ve]
    apply (AFParameterStart.entries_exact G W.robot W.holes C a l b v.c).mpr
    rw [ve] at vm
    change v.v.a.toNat+v.v.l.toNat≤_ ∧ v.v.b.toNat≤_ at cap
    rw [ve] at cap
    simp at cap
    exact ⟨vm,by omega,by omega⟩
  obtain ⟨all,ker,matchEq⟩:=capped_match G vs ns va ha nmax L eq C hc
  have rowsEq:Scan.rows T W.robot W.holes=L.leading++afterAt L.units L.terminal 0:=by
    rw [←eq,AFSourceLayout.rows_eq]
    simp [afterAt]
  have out : ∃ w∈AFParameterStart.init G W.robot W.holes C L,∃ d,GreedyRun w.v (afterAt L.units L.terminal 0) d∧w.c+d+T.dep W.robot≤(B:Int):=by
    rw [matchEq]
    by_cases z:L.leading.length=0
    · rw [if_pos z]
      rw [rowsEq,List.length_eq_zero_iff.mp z,List.nil_append] at g
      exact ⟨v,vmm,c,g,hcost⟩
    · rw [if_neg z]
      rw [rowsEq] at g
      have ko:∀ q∈actualRuns (releaseCurves (AFParameterStart.entries G W.robot W.holes C) L.leading.length (H L.leading)
        (min C (((afterAt L.units L.terminal 0).map Scan.holes).sum)) (min C (((afterAt L.units L.terminal 0).map targets).sum)) (chainFee L.leading)),
        RowKernel AFPhysicalCorridor.tri slope q (makeBatchGroup .release (min C (((afterAt L.units L.terminal 0).map Scan.holes).sum)) (min C (((afterAt L.units L.terminal 0).map targets).sum)) L.leading.length q):=ker
      obtain ⟨w,wm,d,gr,fee⟩:=AFParamCorridor.optimum_forward G vs ns va ha [] L.leading (afterAt L.units L.terminal 0)
        (by simpa using rowsEq.symm) _ C C B slope cc opt all ko (leading_ord L) (leading_next L) vmm real g hcost
      exact ⟨w,wm,d,gr,by omega⟩
  obtain ⟨w,wm,d,gr,le⟩:=out
  have re:=init_real G vs ns va ha nmax L eq C hc w wm
  have rr:RealEntry T W.robot W.holes (beforeAt L.leading L.units 0) (asEntry w):=by simpa [beforeAt,AFZeroSmall.layerRows] using re
  have good:AFMain.Good T W.robot W.holes L.cuts B (L.offset+0,asEntry w):=
    (AFStageReady.site_good T W.robot W.holes L B 0 (by omega) (asEntry w)).mpr ⟨rr,d,greedy_sound gr,le⟩
  have cp:trimCap C (AFParameterStart.init G W.robot W.holes C L):=(AFParameterStart.init_bounds G W.robot W.holes C L).1
  have anc:AFProgress.Anchor (paramPolicy T.vertices.length C L) L.cuts (L.offset+0,asEntry w):=by
    apply (param_anchor _ _ _ _ _).mpr
    right;right;left
    change key w.v≤AFZeroSmall.thresholdAt T.vertices.length L.units 0
    have k: key w.v≤(C:Int):=(cp w wm).2.1
    simp [AFZeroSmall.thresholdAt]
    omega
  exact ⟨w,wm,.inl ⟨anc,good⟩⟩

#print axioms init_complete
#print axioms capped_match
#print axioms init_real
end AFParamInitial

