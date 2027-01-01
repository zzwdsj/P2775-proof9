import AFParamFinal
namespace AFParamFinish
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFPricePhysical AFMainLocal
open AFZeroSmall (LayerUnit layerRows beforeAt afterAt)
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem final_fields {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout) :
    (AFParamFinal.finalPair G s A C L).1=
      ((AFParameterExecution.parameterEvents G s A C L).getLast?.map StageEvent.out).getD (AFParameterStart.init G s A C L) ∧
    (AFParamFinal.finalPair G s A C L).2=
      (AFParameterExecution.parameterEvents G s A C L).flatMap
        (fun e=>computedWrites C (layoutSchedule T.vertices.length L) [e] (AFParameterGeometry.geometry C L)) :=by
  unfold AFParamFinal.finalPair AFParameterExecution.parameterEvents
  refine ⟨causal_final_ordinary _ _ _ _ _ _ _ _,?_⟩
  simpa using causal_final_writes C (layoutSchedule T.vertices.length L) (layoutWins L) (AFParameterGeometry.geometry C L)
    0 (AFParameterGeometry.sites T.vertices.length C L) (AFParameterStart.init G s A C L) []

set_option maxHeartbeats 1000000 in
theorem final_cap_cost {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length) :
    trimCap C (AFParamFinal.finalLabels G s A C L) ∧ CostRange 0 48000000 (AFParamFinal.finalLabels G s A C L):=by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let geom:=AFParameterGeometry.geometry C L
  let es:=AFParameterExecution.parameterEvents G s A C L
  let fs:=AFParamFinal.finalLabels G s A C L
  have mass:=layout_mass_1000 vs va nmax L eq
  have bound:∀ i,sourceCostLimit L i≤48000000:=by
    intro i
    have m:=prefix_weight_cap L mass i
    unfold sourceCostLimit
    omega
  have valid:=AFParameterExecution.parameter_source_valid G vs ns va ha nmax C hc L eq
  have fields:=final_fields G s A C L
  have all:∀ v∈fs,(Valid v.v∧key v.v≤(C:Int)∧v.v.b≤(C:Int))∧0≤v.c∧v.c≤48000000:=by
    intro v vm
    change v∈(AFParamFinal.finalPair G s A C L).1++readInbox (AFParamFinal.finalPair G s A C L).2 L.units.length at vm
    rw [fields.1,fields.2] at vm
    rcases List.mem_append.mp vm with m|m
    · change v∈(es.getLast?.map StageEvent.out).getD (AFParameterStart.init G s A C L) at m
      cases e:es.getLast? with
      | none=>
        simp only [e,Option.map_none,Option.getD_none] at m
        have c:=AFParameterCosts.param_initial_cost G vs ns va ha nmax L eq C hc (exactOrdinaryRule trueLeadTriangle)
        change CostRange 0 (sourceCostLimit L 0) (AFParameterStart.init G s A C L) at c
        have q:=c v m
        have b:=bound 0
        exact ⟨valid.1 v m,by omega,by omega⟩
      | some u=>
        simp only [e,Option.map_some,Option.getD_some] at m
        have um:u∈es:=List.mem_of_getLast? e
        have uc:=valid.2.2 u um
        have i:=AFParamEvents.event_index G s A C L u um
        have h:=AFParamEvents.event_fields G vs ns va ha nmax L eq C hc u um
        have allN : inputCap N (AFParameterGeometry.site N C L u.index).P u.kept:=by
          refine ⟨h.1.1,?_,h.1.2.2⟩
          intro v vm
          obtain ⟨k,b⟩:=h.1.2.1 v vm
          exact ⟨by omega,by omega⟩
        have q:=AFParameterCosts.param_site_cost vs va nmax L eq C hc u.index i u.kept allN
          (AFParamEvents.event_cost G vs ns va ha nmax L eq C hc u um)
        rw [←h.2] at q
        have le:=q v m
        have b:=bound (u.index+1)
        exact ⟨uc.2.2.1 v m,by omega,by omega⟩
    · obtain ⟨w,wm,dst,rfl⟩:=(inbox_members _ _ _).mp m
      obtain ⟨e,em,we⟩:=List.mem_flatMap.mp wm
      have ev:=valid.2.2 e em
      have k:=all_writes_cap (wins:=wins) (geometry:=geom) e ev.1 ev.2.2.2.1
        (fun t tm=>AFParameterGeometry.geometry_good vs va nmax L eq C t tm)
        (fun t _ j _ _=>AFParameterGeometry.geometry_capacity C L t j)
        (fun t _ d hd=>AFParameterGeometry.geometry_last C L t d hd)
      have c:=AFParameterCosts.param_emits_cost vs va nmax L eq C hc e ev.1
        (AFParamEvents.event_cost G vs ns va ha nmax L eq C hc e em) w we
      have b:=bound w.dst
      refine ⟨k.1 w we,?_⟩
      change 0≤w.state.c∧w.state.c≤48000000
      exact ⟨c.1,by omega⟩
  exact ⟨fun v m=>(all v m).1,fun v m=>(all v m).2⟩

theorem candidate_range {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length)
    (v:Lab) (vm:v∈AFParamFinal.finalLabels G s A C L) (c:Int) (finish:finishCandidate L.terminal v=some c):
    0≤c∧c≤49000000:=by
  have h:=(final_cap_cost G vs ns va ha nmax L eq C hc).2 v vm
  have q:=terminal_fee_bound vs va nmax L eq v
  unfold finishCandidate at finish
  split at finish
  · have e:=Option.some.inj finish
    omega
  · contradiction

theorem best_bounds {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length):
    0≤finishBest L.terminal (AFParamFinal.finalLabels G s A C L) ∧ finishBest L.terminal (AFParamFinal.finalLabels G s A C L)≤finishInf:=by
  apply finish_fold_bounds _ _ _ (by decide)
  intro v vm
  unfold finishCell
  cases h:finishCandidate L.terminal v with
  | none=>simp [h,finishInf]
  | some c=>simpa [h] using (candidate_range G vs ns va ha nmax L eq C hc v vm c h).1

theorem finish_budget {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length):
    let fs:=AFParamFinal.finalLabels G s A C L
    let ans:=finishResult (T.dep s) L.terminal fs
    (0≤ans∧ans≤(B:Int))↔∃ v∈fs,∃ c,Run v.v [L.terminal] c∧v.c+c+T.dep s≤B:=by
  let fs:=AFParamFinal.finalLabels G s A C L
  let best:=finishBest L.terminal fs
  have bounds:=best_bounds G vs ns va ha nmax L eq C hc
  change 0≤best∧best≤finishInf at bounds
  have valid:∀ v∈fs,Valid v.v:=fun v vm=>((final_cap_cost G vs ns va ha nmax L eq C hc).1 v vm).1
  change (0≤finishResult (T.dep s) L.terminal fs∧finishResult (T.dep s) L.terminal fs≤(B:Int))↔_
  constructor
  · intro h
    have ne:best≠finishInf:=by
      intro e
      unfold finishResult at h
      change (0≤(if best=finishInf then -1 else best+T.dep s))∧(if best=finishInf then -1 else best+T.dep s)≤(B:Int) at h
      simp [e] at h
    have lo:best<finishInf:=by omega
    obtain ⟨v,vm,c,run,cost⟩:=(finish_best_run L.terminal fs best lo L.terminalTrue valid).mp (Int.le_refl _)
    have e:finishResult (T.dep s) L.terminal fs=best+T.dep s:=by unfold finishResult;rw [if_neg ne]
    exact ⟨v,vm,c,run,by omega⟩
  · rintro ⟨v,vm,c,run,cost⟩
    have he:finishCandidate L.terminal v=some (v.c+c):=(finish_candidate_exact _ _ L.terminalTrue (valid v vm) _).mpr ⟨c,run,rfl⟩
    have rc:=candidate_range G vs ns va ha nmax L eq C hc v vm (v.c+c) he
    have lo:v.c+c<finishInf:=by unfold finishInf;omega
    have be:best≤v.c+c:=(finish_best_run L.terminal fs (v.c+c) lo L.terminalTrue valid).mpr ⟨v,vm,c,run,Int.le_refl _⟩
    have ne:best≠finishInf:=by omega
    have h:finishResult (T.dep s) L.terminal fs=best+T.dep s:=by unfold finishResult;rw [if_neg ne]
    rw [h]
    omega

#print axioms final_fields
#print axioms final_cap_cost
#print axioms candidate_range
#print axioms finish_budget
end AFParamFinish

