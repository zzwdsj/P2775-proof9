import AFParamCausalProof
namespace AFParamGlobalStage
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFMain AFProgress AFPrice AFPricePhysical AFPhysicalBatch AFStageReady AFStageNormalizeCover
open AFStageCausal hiding LocalSound LocalStage ReadyAt ready_advance causal_verify causal_sound ready_final
open AFParamCausalProof
open AFMainLocal (asEntry)
open AFZeroSmall (beforeAt afterAt)
abbrev Lab:=P2775Temporal.AFBridge.Label
theorem source_local_stage {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (C:Nat) (hc:C≤T.vertices.length) (cc:OptimalCappedBudget.cap G ⟨s,A⟩≤C)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (opt:AFGlobal.PhysicalOpt T s A B)
    (i:Nat) (hi:i<L.units.length) (a:SiteArgs) (f:List Lab) (ws:List Bridge.Write)
    (fr:LabelReal T s A L i f) (wr:WritesReal T s A L ws)
    (fc:trimCap C f) (wc:WritesCap C ws) (zero:i=0→ws=[])
    (em:exactStageRecord C (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)∈AFParameterExecution.parameterEvents G s A C L):
    let e:=exactStageRecord C (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)
    LocalStage C T s A L B i f ws e:=by
  let n:=C
  let xs:=layoutSchedule T.vertices.length L
  let wins:=layoutWins L
  let q:=readInbox ws i
  let e:=exactStageRecord n xs wins i a f q
  have qr:=read_real wr (i:=i)
  have qc:=read_cap wc (i:=i)
  have real:∀ v∈e.kept,RealEntry T s A (beforeAt L.leading L.units i) (asEntry v):=by
    intro v vm
    change v∈keptStage n xs wins i f q at vm
    have pre:v∈preStage n i f q:=(List.mem_filter.mp vm).1
    unfold preStage at pre
    split at pre
    · exact fr v pre
    · have m:=compress_sound (List.mem_filter.mp pre).1
      rcases List.mem_append.mp m with m|m
      · exact qr v m
      · exact fr v m
  have ev:=(AFParameterExecution.parameter_source_valid G vs ns va ha nmax C hc L eq).2.2 e em
  have words:∀ v∈e.kept,Bridge.Word v.c:=ev.2.2.2.1
  have cost:=AFParamEvents.event_cost G vs ns va ha nmax L eq C hc e em
  have nonneg:∀ v∈e.kept,0≤v.c:=fun v vm=>(cost v vm).1
  have ctx:=AFParamEvents.event_ordinary (W:=⟨s,A⟩) G vs ns va ha nmax L eq C B hc cc opt e em hi real
  have wcap:=all_writes_cap (wins:=wins) (geometry:=AFParameterGeometry.geometry C L) e ev.1 words
    (fun t tm=>AFParameterGeometry.geometry_good vs va nmax L eq C t tm)
    (fun t _ j _ _=>AFParameterGeometry.geometry_capacity C L t j)
    (fun t _ d hd=>AFParameterGeometry.geometry_last C L t d hd)
  have sound:LocalSound C T s A L i e:=by
    refine ⟨?_,?_,ev.2.2.1,wcap.1⟩
    · intro z zm
      rw [ctx.2] at zm
      exact AFParamOrdinaryReal.unit_real hi ctx.1 real z zm
    · intro w wm
      have z:=AFParamWriteSound.active_writes_real C hc vs va nmax L eq e hi (fun v vm=>AFMainLocal.real_entry_valid (real v vm)) words nonneg real w wm
      exact z.2
  refine ⟨sound,?_⟩
  intro h
  have hreal:∀ v∈(if i=0 then f else q++f),RealEntry T s A (beforeAt L.leading L.units i) (asEntry v):=by
    intro v vm
    split at vm
    · exact fr v vm
    · rcases List.mem_append.mp vm with m|m
      · exact qr v m
      · exact fr v m
  have hg:∃ v∈(if i=0 then f else q++f),AFParamReady.paramReady T s A L C B i (asEntry v):=by
    obtain ⟨v,m,ready⟩:=h
    change v∈f++q at m
    refine ⟨v,?_,ready⟩
    by_cases i0:i=0
    · have e0:=zero i0
      have q0:q=[]:=by simp [q,e0,readInbox]
      simp [i0,q0] at m ⊢
      exact m
    · simp [i0]
      rcases List.mem_append.mp m with m|m
      · exact .inr m
      · exact .inl m
  obtain ⟨v,vm,ready⟩:=AFParamReady.pre_stage_cover vs ns va ha L eq C hc i hi f q fc qc opt hreal hg
  have vm':v∈e.kept:=vm
  have pp:=AFParamProgress.ordinary_progress G C hc cc vs ns va ha nmax L eq e hi _ ctx.1 words nonneg real v vm' opt ready
  rcases pp with ⟨z,zm,zg⟩|⟨z,zm,lt,bound,zg⟩
  · exact .inl ⟨z,by rw [ctx.2];exact zm,zg⟩
  · exact .inr ⟨z,zm,by change i<z.dst at lt;omega,zg⟩


#print axioms source_local_stage
end AFParamGlobalStage

