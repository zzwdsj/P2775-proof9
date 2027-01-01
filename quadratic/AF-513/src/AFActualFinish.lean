import AFActualInitial
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows beforeAt afterAt)
open AFReadyDispatch AFPricePhysical AFMainLocal

theorem source_event_out_actual {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes)
    (L:AFSourceLayout.Layout) (e:StageEvent) (em:e∈exactSourceEvents G s A L) :
    e.out=exactSiteAfter (sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index) e.kept := by
  have h:=event_exact_out T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
    (fun t=>geometryFromSlice t (layoutSlice L t)) 0 (trueSourceSites T.vertices.length L)
    (exactSourceInit G s A L) [] e em
  obtain ⟨b,be,oe⟩:=h.2
  have hi:=(exact_source_event_site G s A L e em).1
  simp [trueSourceSites,sourceSites,List.getElem?_map,List.getElem?_range hi] at be
  rw [oe,←be]

theorem source_final_cap_cost {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    trimCap T.vertices.length (exactSourceFinal G s A L) ∧ CostRange 0 48000000 (exactSourceFinal G s A L) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let es:=exactSourceEvents G s A L
  have mass:=layout_mass_1000 vs va nmax L eq
  have bound:∀ i,sourceCostLimit L i≤48000000:=by
    intro i
    have m:=prefix_weight_cap L mass i
    unfold sourceCostLimit
    omega
  have valid:=exact_source_valid G vs ns va ha nmax L eq
  have all:∀ v∈exactSourceFinal G s A L,
      (Valid v.v∧key v.v≤(n:Int)∧v.v.b≤(n:Int))∧0≤v.c∧v.c≤48000000:=by
    intro v vm
    rcases (source_final_members G s A L v).mp vm with m|m
    · change v∈(es.getLast?.map StageEvent.out).getD (exactSourceInit G s A L) at m
      cases e:es.getLast? with
      | none=>
        simp only [e,Option.map_none,Option.getD_none] at m
        have c:=true_initial_cost G vs ns va ha nmax L eq (exactOrdinaryRule trueLeadTriangle)
        change CostRange 0 (sourceCostLimit L 0) (exactSourceInit G s A L) at c
        have q:=c v m
        have b:=bound 0
        exact ⟨valid.1 v m,by omega,by omega⟩
      | some u=>
        simp only [e,Option.map_some,Option.getD_some] at m
        have um:u∈es:=List.mem_of_getLast? e
        have uc:=valid.2.2 u um
        have i:u.index<L.units.length:=(exact_source_event_site G s A L u um).1
        have h:=source_event_ordinary G vs ns va ha nmax L eq u um
        have q:=exact_source_site_cost_bound vs va nmax L eq u.index i u.kept h.1.all (source_event_cost G vs ns va ha nmax L eq u um)
        rw [←source_event_out_actual G s A L u um] at q
        have le:=q v m
        have b:=bound (u.index+1)
        exact ⟨uc.2.2.1 v m,by omega,by omega⟩
    · change v∈readInbox (computedWrites n xs es geom) L.units.length at m
      obtain ⟨w,wm,dst,rfl⟩:=(inbox_members _ _ _).mp m
      obtain ⟨e,em,we⟩:=(global_write_singleton n xs es (exact_source_events_nodup G s A L) geom w).mp wm
      have ev:=valid.2.2 e em
      have k:=all_writes_cap (wins:=wins) (geometry:=geom) e ev.1 ev.2.2.2.1
        (fun t tm=>geometry_from_slice_good n wins t (layoutSlice L t) (layout_slice_geom vs va nmax L eq t tm))
        (fun t _ j _ _=>layout_slice_capacity vs va L eq t j)
        (fun t _ d hd=>geometry_from_slice_last t (layoutSlice L t) d hd)
      have c:=stage_emits_cost vs va nmax L eq e ev.1 (source_event_cost G vs ns va ha nmax L eq e em) w we
      have b:=bound w.dst
      refine ⟨k.1 w we,?_⟩
      change 0≤w.state.c∧w.state.c≤48000000
      exact ⟨c.1,by omega⟩
  exact ⟨fun v m=>(all v m).1,fun v m=>(all v m).2⟩

theorem terminal_fee_bound {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (v:Label) :
    0≤AFPhysicalTerminal.finishFee L.terminal v.v ∧ AFPhysicalTerminal.finishFee L.terminal v.v≤1000000 := by
  have rm:L.terminal∈Scan.rows T s A:=by rw [←eq,AFSourceLayout.rows_eq];simp
  have cap:=Scan.capacity_totals (A:=A) vs va
  dsimp only at cap
  have d:∀ x∈L.terminal.side,x≤1000:=fun x m=>Nat.le_trans (source_row_depth_bound L.terminal rm x m) nmax
  have len:L.terminal.side.length≤1000:=by
    have m:1+L.terminal.side.length∈(Scan.rows T s A).map (fun r=>1+r.side.length):=List.mem_map.mpr ⟨_,rm,rfl⟩
    have le:∀ xs:List Nat,∀ a∈xs,a≤xs.sum:=by
      intro xs
      induction xs with
      | nil=>simp
      | cons x xs ih=>
        intro a am
        rcases List.mem_cons.mp am with rfl|am
        · simp
        · have h:=ih a am
          simp only [List.sum_cons]
          omega
    have q:=le _ _ m
    omega
  have h:=AFSparseKernel.pref_values L.terminal len d (AFPhysicalTerminal.finishM L.terminal v.v)
  exact h

theorem source_candidate_range {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (v:Label) (vm:v∈exactSourceFinal G s A L) (c:Int)
    (hc:finishCandidate L.terminal v=some c) : 0≤c∧c≤49000000 := by
  have h:=(source_final_cap_cost G vs ns va ha nmax L eq).2 v vm
  have q:=terminal_fee_bound vs va nmax L eq v
  unfold finishCandidate at hc
  split at hc
  · have e:=Option.some.inj hc
    omega
  · contradiction

theorem finish_fold_bounds (r:Layer) (fs:List Label) (b:Int)
    (base:0≤b∧b≤finishInf) (cells:∀ v∈fs,0≤finishCell r v) :
    0≤fs.foldl (fun b v=>min b (finishCell r v)) b∧
    fs.foldl (fun b v=>min b (finishCell r v)) b≤b := by
  induction fs generalizing b with
  | nil=>simp [base.1]
  | cons v vs ih=>
    have m:0≤min b (finishCell r v):=by
      have h:=cells v (by simp)
      omega
    have z:=ih (min b (finishCell r v)) ⟨m,by omega⟩ (fun v vm=>cells v (by simp [vm]))
    simp only [List.foldl_cons]
    exact ⟨z.1,by omega⟩

theorem source_finish_best_bounds {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    0≤finishBest L.terminal (exactSourceFinal G s A L) ∧
    finishBest L.terminal (exactSourceFinal G s A L)≤finishInf := by
  apply finish_fold_bounds _ _ _ (by decide)
  intro v vm
  unfold finishCell
  cases h:finishCandidate L.terminal v with
  | none=>simp [h,finishInf]
  | some c=>simpa [h] using (source_candidate_range G vs ns va ha nmax L eq v vm c h).1

theorem source_finish_budget {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    let fs:=exactSourceFinal G s A L
    let ans:=finishResult (T.dep s) L.terminal fs
    (0≤ans∧ans≤(B:Int)) ↔ ∃ v∈fs,∃ c,Run v.v [L.terminal] c ∧ v.c+c+T.dep s≤B := by
  let fs:=exactSourceFinal G s A L
  let best:=finishBest L.terminal fs
  have bounds:=source_finish_best_bounds G vs ns va ha nmax L eq
  change 0≤best∧best≤finishInf at bounds
  have valid:∀ v∈fs,Valid v.v:=fun v vm=>((source_final_cap_cost G vs ns va ha nmax L eq).1 v vm).1
  change (0≤finishResult (T.dep s) L.terminal fs∧finishResult (T.dep s) L.terminal fs≤(B:Int)) ↔ _
  constructor
  · intro h
    have ne:best≠finishInf:=by
      intro e
      unfold finishResult at h
      change (0≤(if best=finishInf then -1 else best+T.dep s))∧(if best=finishInf then -1 else best+T.dep s)≤(B:Int) at h
      simp [e] at h
    have lo:best<finishInf:=by omega
    obtain ⟨v,vm,c,run,cost⟩:=(finish_best_run L.terminal fs best lo L.terminalTrue valid).mp (Int.le_refl _)
    have e:finishResult (T.dep s) L.terminal fs=best+T.dep s:=by unfold finishResult; rw [if_neg ne]
    exact ⟨v,vm,c,run,by omega⟩
  · rintro ⟨v,vm,c,run,cost⟩
    have he:finishCandidate L.terminal v=some (v.c+c):=(finish_candidate_exact _ _ L.terminalTrue (valid v vm) _).mpr ⟨c,run,rfl⟩
    have rc:=source_candidate_range G vs ns va ha nmax L eq v vm (v.c+c) he
    have lo:v.c+c<finishInf:=by unfold finishInf;omega
    have be:best≤v.c+c:=(finish_best_run L.terminal fs (v.c+c) lo L.terminalTrue valid).mpr ⟨v,vm,c,run,Int.le_refl _⟩
    have ne:best≠finishInf:=by omega
    have h:finishResult (T.dep s) L.terminal fs=best+T.dep s:=by unfold finishResult;rw [if_neg ne]
    rw [h]
    omega

#print axioms source_event_out_actual
#print axioms source_final_cap_cost
#print axioms terminal_fee_bound
#print axioms source_candidate_range
#print axioms finish_fold_bounds
#print axioms source_finish_best_bounds
#print axioms source_finish_budget
end P2775Temporal.AFBridge