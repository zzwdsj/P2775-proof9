import AFParameterCosts
namespace AFParameterCausal
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
set_option maxHeartbeats 1500000 in
theorem parameter_causal_all_cost {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (C:Nat) (hc:C≤T.vertices.length)
    (i fuel : Nat) (range:i+fuel≤L.units.length)
    (f : List AFBridge.Label) (fc:trimCap C f) (cost:CostRange 0 (sourceCostLimit L i) f)
    (ws : List Bridge.Write) (wc:writesCap C ws) (wcost:WritesCost L ws) :
    let n:=C
    let xs:=layoutSchedule T.vertices.length L
    let wins:=layoutWins L
    let geometry:=fun t=>AFParameterGeometry.geometry C L t
    let as:=(List.range' i fuel).map (AFParameterGeometry.site T.vertices.length C L)
    ∀ p∈runCausalExact n xs wins geometry i as f ws,
      CostRange 0 (sourceCostLimit L p.1.index) p.1.kept ∧ (∀ v∈p.1.kept,Bridge.Word v.c) ∧
      p.1.groups.ok n ∧ trimCap n p.1.out ∧ (0<p.1.index→statesBound n p.1.groups.P p.1.kept) := by
  let n:=C
  let xs:=layoutSchedule T.vertices.length L
  let wins:=layoutWins L
  let geometry:=fun t=>AFParameterGeometry.geometry C L t
  let site:=AFParameterGeometry.site T.vertices.length C L
  change ∀ p∈runCausalExact n xs wins geometry i ((List.range' i fuel).map site) f ws,
    CostRange 0 (sourceCostLimit L p.1.index) p.1.kept ∧ (∀ v∈p.1.kept,Bridge.Word v.c) ∧
      p.1.groups.ok n ∧ trimCap n p.1.out ∧ (0<p.1.index→statesBound n p.1.groups.P p.1.kept)
  have mass:=layout_mass_1000 vs va nmax L eq
  have len:wins.length=xs.length := by simp [wins,xs,layoutWins,window_length,layout_schedule_length]
  induction fuel generalizing i f ws with
  | zero=>simp [runCausalExact]
  | succ fuel ih=>
    have hi:i<L.units.length:=by omega
    have hidx:i<xs.length:=by rw [layout_schedule_length];exact hi
    let a:=site i
    let q:=readInbox ws i
    let ev:=exactStageRecord n xs wins i a f q
    let next:=computedWrites n xs [ev] geometry
    let rest:=runCausalExact n xs wins geometry (i+1) ((List.range' (i+1) fuel).map site) ev.out (ws++next)
    have qc:=read_inbox_cap n ws wc i
    have cq:=inbox_cost L ws wcost i
    have kv:trimCap n ev.kept := by
      intro v vm
      exact pre_stage_cap n i f q fc qc v (List.mem_filter.mp vm).1
    have kc:CostRange 0 (sourceCostLimit L i) ev.kept := kept_cost n i xs wins f q _ _ cost cq
    have kw:∀ v∈ev.kept,Bridge.Word v.c := fun v vm=>costlimit_word L mass i v.c (kc v vm)
    have p:=AFParameterGeometry.site_width T.vertices.length C L i hi
    have ag:=AFParameterGeometry.site_good vs va L eq C i hi
    have kcap:=kept_stage_cap n xs wins i hidx len f q fc qc
    have kc0:inputCap n a.P ev.kept:=by rw [p];exact kcap
    have outCap:trimCap n ev.out:= (exact_site_after_good n a ev.kept ag kc0).2
    have outCost:CostRange 0 (sourceCostLimit L (i+1)) ev.out :=
      AFParameterCosts.param_site_cost vs va nmax L eq C hc i hi _
        ⟨kc0.1,fun v vm=>⟨by have q:=(kc0.2.1 v vm).1;omega,by have q:=(kc0.2.1 v vm).2;omega⟩,kc0.2.2⟩ kc
    have new:=all_writes_cap (wins:=wins) (geometry:=geometry) ev kv kw
      (fun t tm=>AFParameterGeometry.geometry_good vs va nmax L eq C t tm)
      (fun t _ j _ _=>AFParameterGeometry.geometry_capacity C L t j)
      (fun t _ d hd=>AFParameterGeometry.geometry_last C L t d hd)
    have newCost:WritesCost L next:=AFParameterCosts.param_emits_cost vs va nmax L eq C hc ev kv kc
    have wcNext:writesCap n (ws++next) := by
      intro w wm;rcases List.mem_append.mp wm with a|b
      · exact wc w a
      · exact new.1 w b
    have costNext:WritesCost L (ws++next) := by
      intro w wm;rcases List.mem_append.mp wm with a|b
      · exact wcost w a
      · exact newCost w b
    intro p pm
    rw [List.range'_succ,List.map_cons] at pm
    change p∈(ev,q)::rest at pm
    rcases List.mem_cons.mp pm with rfl|m
    · refine ⟨kc,kw,exact_site_groups_ok n a ev.kept ag kc0,outCap,?_⟩
      intro h
      change statesBound n a.P ev.kept
      rw [p]
      exact kept_stage_states n xs wins i h hidx len f q fc qc
    · exact ih (i+1) (by omega) ev.out outCap outCost (ws++next) wcNext costNext p m




#print axioms parameter_causal_all_cost
end AFParameterCausal

