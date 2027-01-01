import AFStageGlobal
import AFOutputSpec
namespace AFStrictQuadratic
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFStageReady AFStageCausal AFStageGlobal
open AFMainLocal (asEntry)
open AFZeroSmall (beforeAt layerRows)
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem exact_final_real {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    LabelReal T s A L L.units.length (exactSourceFinalPair G s A L).1∧
    WritesReal T s A L (exactSourceFinalPair G s A L).2:=by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let as:=trueSourceSites n L
  let f:=exactSourceInit G s A L
  let allowed:=exactSourceEvents G s A L
  have len:0+as.length=L.units.length:=by simp [as,trueSourceSites,sourceSites]
  have initR:LabelReal T s A L 0 f:=by
    intro v vm
    simpa [beforeAt,layerRows] using initial_real G vs ns va ha nmax L eq v vm
  have initCap:trimCap n f:=(exact_source_valid G vs ns va ha nmax L eq).1
  have res:=causal_sound (T:=T) (s:=s) (A:=A) (L:=L) allowed 0 as f [] len
    (fun e em=>em)
    (fun j hj a f ws em _ fr wr _ _=>source_local_sound G vs ns va ha nmax L eq j hj a f ws fr wr em)
    (by intro; rfl) initR (by simp [WritesReal]) initCap (by simp [WritesCap])
  exact res

theorem exact_final_ready {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (sol:SolvesWithin T ⟨s,A⟩ B) (opt:AFGlobal.PhysicalOpt T s A B):
    ReadyAt T s A L B L.units.length (exactSourceFinalPair G s A L).1 (exactSourceFinalPair G s A L).2:=by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let as:=trueSourceSites n L
  let f:=exactSourceInit G s A L
  let allowed:=exactSourceEvents G s A L
  have len:0+as.length=L.units.length:=by simp [as,trueSourceSites,sourceSites]
  obtain ⟨initR,ready⟩:=initial_site_ready G vs ns va ha nmax L eq sol
  have initCap:trimCap n f:=(exact_source_valid G vs ns va ha nmax L eq).1
  have res:=causal_verify (T:=T) (s:=s) (A:=A) (L:=L) (B:=B) allowed 0 as f [] len
    (fun e em=>em)
    (fun j hj a f ws em zero fr wr fc wc=>source_local_stage G vs ns va ha nmax L eq opt j hj a f ws fr wr fc wc zero em)
    (by intro;rfl) initR (by simp [WritesReal]) initCap (by simp [WritesCap]) ready
  exact res.2.2

theorem exact_final_complete {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (sol:SolvesWithin T ⟨s,A⟩ B):
    ∃ v∈exactSourceFinal G s A L,∃ c,P2775Temporal.AFBridge.Run v.v [L.terminal] c∧v.c+c+T.dep s≤B:=by
  obtain ⟨b,ble,bs,bmin⟩:=AFParkGreedy.least_exists_below (SolvesWithin T ⟨s,A⟩) B sol
  have opt:AFGlobal.PhysicalOpt T s A b:=by
    intro j h
    by_cases hlt:j<b
    · exact False.elim (bmin j hlt h)
    · omega
  have g:=exact_final_ready G vs ns va ha nmax L eq bs opt
  have wr:=(exact_final_real G vs ns va ha nmax L eq).2
  obtain ⟨v,vm,vr⟩:=ready_final wr g
  obtain ⟨_,c,run,fee⟩:=final_ready_to_run vr
  exact ⟨v,vm,c,run,by omega⟩

-- End-to-end executable-algorithm mathematical model (actual seed,
-- actual directory/sparse selectors/certified SMAWK, actual ticket requests,
-- actual source parking & virtual recovery, causal inbox, real finish).
-- No hidden algorithm-correctness or optimization hypotheses.
theorem quadratic_result {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    resultSpec T ⟨s,A⟩ (finishResult (T.dep s) L.terminal (exactSourceFinal G s A L)):=by
  obtain ⟨fr,wr⟩:=exact_final_real G vs ns va ha nmax L eq
  exact source_output_spec_if_verified G vs ns va ha nmax L eq (final_real_of_pair G L fr wr)
    (fun B sol=>exact_final_complete G vs ns va ha nmax L eq sol)

#print axioms exact_final_real
#print axioms exact_final_ready
#print axioms exact_final_complete
#print axioms quadratic_result
end AFStrictQuadratic
