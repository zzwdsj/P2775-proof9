import AFParamSound
import AFParamFinish
namespace AFParamFinalSound
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFMain AFProgress AFPrice AFPricePhysical AFPhysicalBatch AFStageReady AFStageNormalizeCover
open AFStageCausal hiding LocalSound LocalStage ReadyAt ready_advance causal_verify causal_sound ready_final
open AFParamCausalProof
open AFMainLocal (asEntry)
open AFZeroSmall (beforeAt afterAt layerRows)
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem source_local_sound {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (C:Nat) (hc:C≤T.vertices.length)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (i:Nat) (hi:i<L.units.length) (a:SiteArgs) (f:List Lab) (ws:List Bridge.Write)
    (fr:LabelReal T s A L i f) (wr:WritesReal T s A L ws)
    (em:exactStageRecord C (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)∈AFParameterExecution.parameterEvents G s A C L):
    let e:=exactStageRecord C (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)
    LocalSound C T s A L i e:=by
  let n:=C
  let xs:=layoutSchedule T.vertices.length L
  let wins:=layoutWins L
  let geom:=AFParameterGeometry.geometry C L
  let q:=readInbox ws i
  let e:=exactStageRecord n xs wins i a f q
  have qr:=read_real wr (i:=i)
  have real:∀ v∈e.kept,RealEntry T s A (beforeAt L.leading L.units i) (asEntry v):=by
    intro v vm
    change v∈keptStage n xs wins i f q at vm
    have pre: v∈preStage n i f q:=(List.mem_filter.mp vm).1
    unfold preStage at pre
    split at pre
    · exact fr v pre
    · have m:=compress_sound (List.mem_filter.mp pre).1
      rcases List.mem_append.mp m with m|m
      · exact qr v m
      · exact fr v m
  have valid:∀ v∈e.kept,Valid v.v:=fun v vm=>AFMainLocal.real_entry_valid (real v vm)
  have ev:=(AFParameterExecution.parameter_source_valid G vs ns va ha nmax C hc L eq).2.2 e em
  have words:∀ v∈e.kept,Bridge.Word v.c:=ev.2.2.2.1
  have cost:=AFParamEvents.event_cost G vs ns va ha nmax L eq C hc e em
  have nonneg:∀ v∈e.kept,0≤v.c:=fun v vm=>(cost v vm).1
  have writes:=all_writes_cap (wins:=wins) (geometry:=geom) e ev.1 words
        (fun t tm=>AFParameterGeometry.geometry_good vs va nmax L eq C t tm)
        (fun t _ j _ _=>AFParameterGeometry.geometry_capacity C L t j)
        (fun t _ d hd=>AFParameterGeometry.geometry_last C L t d hd)
  refine ⟨?_,?_,ev.2.2.1,writes.1⟩
  · intro z zm
    exact AFParamSound.event_output_real G vs ns va ha nmax L eq C hc e em hi real z zm
  · intro w wm
    have z:=AFParamWriteSound.active_writes_real C hc vs va nmax L eq e hi valid words nonneg real w wm
    exact z.2



theorem final_real {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T W.robot W.holes)
    (C:Nat) (hc:C≤T.vertices.length):
    LabelReal T W.robot W.holes L L.units.length (AFParamFinal.finalPair G W.robot W.holes C L).1 ∧
    WritesReal T W.robot W.holes L (AFParamFinal.finalPair G W.robot W.holes C L).2:=by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let geom:=AFParameterGeometry.geometry C L
  let sites:=AFParameterGeometry.sites N C L
  let f:=AFParameterStart.init G W.robot W.holes C L
  let allowed:=AFParameterExecution.parameterEvents G W.robot W.holes C L
  have len:0+sites.length=L.units.length:=by simp [sites,AFParameterGeometry.sites]
  have initR:LabelReal T W.robot W.holes L 0 f:=by
    intro v vm
    simpa [beforeAt,layerRows] using AFParamInitial.init_real G vs ns va ha nmax L eq C hc v vm
  have initCap:trimCap C f:=(AFParameterStart.init_bounds G W.robot W.holes C L).1
  exact causal_sound (T:=T) (s:=W.robot) (A:=W.holes) (L:=L) (C:=C) allowed 0 sites f [] len
    (fun e em=>em)
    (fun j hj a f ws em zero fr wr fc wc=>source_local_sound G vs ns va ha C hc nmax L eq j hj a f ws fr wr em)
    (by intro;rfl) initR (by simp [WritesReal]) initCap (by simp [WritesCap])

theorem final_labels_real {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T W.robot W.holes)
    (C:Nat) (hc:C≤T.vertices.length):
    ∀ v∈AFParamFinal.finalLabels G W.robot W.holes C L,
    RealEntry T W.robot W.holes (beforeAt L.leading L.units L.units.length) (asEntry v):=by
  obtain ⟨fr,wr⟩:=final_real G vs ns va ha nmax L eq C hc
  intro v vm
  unfold AFParamFinal.finalLabels at vm
  rcases List.mem_append.mp vm with m|m
  · exact fr v m
  · exact AFStageCausal.read_real wr v m

-- Unconditional, including no solution and every integer candidate.
theorem result {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T W.robot W.holes)
    (C:Nat) (hc:C≤T.vertices.length) (cc:OptimalCappedBudget.cap G W≤C):
    resultSpec T W (finishResult (T.dep W.robot) L.terminal (AFParamFinal.finalLabels G W.robot W.holes C L)):=by
  have bound:=AFParamFinish.best_bounds G vs ns va ha nmax L eq C hc
  have shape:finishResult (T.dep W.robot) L.terminal (AFParamFinal.finalLabels G W.robot W.holes C L)= -1 ∨
      0≤finishResult (T.dep W.robot) L.terminal (AFParamFinal.finalLabels G W.robot W.holes C L):=by
    unfold finishResult
    dsimp only
    split
    · exact .inl rfl
    · exact .inr (by omega)
  apply output_from_all_budgets shape
  intro B
  have h:=AFParamFinish.finish_budget (B:=B) G vs ns va ha nmax L eq C hc
  dsimp only at h
  rw [h]
  constructor
  · rintro ⟨v,vm,c,run,le⟩
    exact physical_terminal_if_real vs ns va ha eq v (final_labels_real G vs ns va ha nmax L eq C hc v vm) c run le
  · exact AFParamFinal.final_complete G vs ns va ha nmax L eq C B hc cc

#print axioms source_local_sound
#print axioms final_real
#print axioms final_labels_real
#print axioms result
end AFParamFinalSound

