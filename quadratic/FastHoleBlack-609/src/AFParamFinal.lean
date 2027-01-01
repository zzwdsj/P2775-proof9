import AFParamGlobalStage
namespace AFParamFinal
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFStageReady
open AFStageCausal hiding LocalSound LocalStage ReadyAt ready_advance causal_verify causal_sound ready_final
open AFParamCausalProof
open AFMainLocal (asEntry)
open AFZeroSmall (beforeAt layerRows afterAt)
abbrev Lab:=P2775Temporal.AFBridge.Label

def finalPair {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):=
  causalFinalPair C (layoutSchedule T.vertices.length L) (layoutWins L) (AFParameterGeometry.geometry C L)
    0 (AFParameterGeometry.sites T.vertices.length C L) (AFParameterStart.init G s A C L) []

def finalLabels {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):=
  (finalPair G s A C L).1++readInbox (finalPair G s A C L).2 L.units.length

theorem final_ready {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T W.robot W.holes)
    (C B:Nat) (hc:C≤T.vertices.length) (cc:OptimalCappedBudget.cap G W≤C)
    (sol:SolvesWithin T W B) (opt:TeachingOptFilter.Opt T W B):
    LabelReal T W.robot W.holes L L.units.length (finalPair G W.robot W.holes C L).1 ∧
    WritesReal T W.robot W.holes L (finalPair G W.robot W.holes C L).2 ∧
    ReadyAt C T W.robot W.holes L B L.units.length (finalPair G W.robot W.holes C L).1 (finalPair G W.robot W.holes C L).2:=by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let geom:=AFParameterGeometry.geometry C L
  let sites:=AFParameterGeometry.sites N C L
  let f:=AFParameterStart.init G W.robot W.holes C L
  let allowed:=AFParameterExecution.parameterEvents G W.robot W.holes C L
  have len:0+sites.length=L.units.length:=by simp [sites,AFParameterGeometry.sites]
  obtain ⟨v,vm,ready⟩:=AFParamInitial.init_complete G vs ns va ha nmax L eq C B hc cc sol opt
  have initR:LabelReal T W.robot W.holes L 0 f:=by
    intro v vm
    simpa [beforeAt,layerRows] using AFParamInitial.init_real G vs ns va ha nmax L eq C hc v vm
  have initCap:trimCap C f:=(AFParameterStart.init_bounds G W.robot W.holes C L).1
  exact causal_verify (T:=T) (s:=W.robot) (A:=W.holes) (L:=L) (B:=B) (C:=C) allowed 0 sites f [] len
    (fun e em=>em)
    (fun j hj a f ws em zero fr wr fc wc=>AFParamGlobalStage.source_local_stage G vs ns va ha C hc cc nmax L eq opt j hj a f ws fr wr fc wc zero em)
    (by intro;rfl) initR (by simp [WritesReal]) initCap (by simp [WritesCap]) (.inl ⟨v,vm,ready⟩)

theorem final_complete {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T W.robot W.holes)
    (C B:Nat) (hc:C≤T.vertices.length) (cc:OptimalCappedBudget.cap G W≤C)
    (sol:SolvesWithin T W B):
    ∃ v∈finalLabels G W.robot W.holes C L,∃ c,AFBridge.Run v.v [L.terminal] c∧v.c+c+T.dep W.robot≤B:=by
  obtain ⟨m,ml,ms,opt⟩:=OptimalCappedBudget.min_solution B sol
  have h:=final_ready G vs ns va ha nmax L eq C m hc cc ms opt
  obtain ⟨v,vm,ready⟩:=ready_final h.2.1 h.2.2
  have good:=AFProgress.ready_good ready
  obtain ⟨real,c,run,le⟩:=(AFStageReady.site_good T W.robot W.holes L m L.units.length (by omega) (asEntry v)).mp good
  change v.c+c+T.dep W.robot≤(m:Int) at le
  exact ⟨v,vm,c,by simpa [afterAt] using run,by change v.c+c+T.dep W.robot≤(B:Int);omega⟩

#print axioms final_ready
#print axioms final_complete
end AFParamFinal

