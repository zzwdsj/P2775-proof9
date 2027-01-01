import AFParamEvents
namespace AFParamOrdinaryCover
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFMain AFProgress AFMainLocal AFPrice AFPricePhysical
open AFZeroSmall (LayerUnit layerRows layerWeight beforeAt afterAt thresholdAt)
open AFReadyDispatch AFPhysicalBatch AFStageReady AFStageGeometry AFStageHighCover AFStageOrdinaryCover
open AFParamReady
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem good_cap {T:RootedTree} {s B i C:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (eq:L.rows=rows T s A) (hi:i≤L.units.length)
    (cc:OptimalCappedBudget.cap G ⟨s,A⟩≤C) (opt:TeachingOptFilter.Opt T ⟨s,A⟩ B)
    {e:Entry} (g:Good T s A L.cuts B (L.offset+i,e)):key e.state≤(C:Int):=by
  obtain ⟨real,n,run,bound⟩:=(site_good T s A L B i hi e).mp g
  have sh:=AFSourceLayout.prefix_split L (L.offset+i)
  rw [←AFSourceLayout.cut_pre,←AFSourceLayout.cut_post,AFSourceLayout.site_prefix L i hi,AFSourceLayout.site_post L i hi,eq] at sh
  have h:=AFUniversalResult.real_entry_optimal_cap (W:=⟨s,A⟩) G vs ns va ha sh real run bound opt
  have v:=real_entry_valid real
  unfold key Valid at *
  omega

theorem site_short {T:RootedTree} {s C B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e:Entry}
    (hi:i<L.units.length)
    (h:RealEntry T s A (beforeAt L.leading L.units i) e)
    {n:Int} (g:AFHighClass.UnitShort e.state L.units[i] (L.units.drop (i+1)) L.terminal n)
    (bound:e.cost+n+T.dep s≤B):paramReady T s A L C B i e:=by
  right
  obtain ⟨qs,tail,w,c,d,rows,trace,zero,stations,window,run,cost⟩:=g
  refine ⟨(site_real T s A L i (by omega) e).mpr h,qs,w,c,tail,d,trace,zero,?_,stations,?_,run,by change e.cost+c+d+T.dep s≤B;omega⟩
  · rw [AFSourceLayout.site_post L i (by omega),afterAt,AFStageHighCover.suffix_cons_units L i hi]
    exact rows.symm
  · unfold paramPolicy AFSourceLayout.Layout.policy
    simp only [Nat.add_sub_cancel_left]
    rw [AFStageHighCover.suffix_cons_units L i hi]
    exact window


theorem site_anchor_small_growth {T:RootedTree} {s B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e:Entry}
    (C:Nat) (hc:C≤T.vertices.length) (eq:L.rows=rows T s A) (vs:T.valid s) (va:ValidHoles T.cutTree A) (hi:i<L.units.length)
    (h:Good T s A L.cuts B (L.offset+(i+1),e))
    (small:key e.state≤thresholdAt T.vertices.length L.units i+3*L.units[i].weight)
    (kcap:key e.state≤(C:Int)):
    paramReady T s A L C B (i+1) e:=by
  left
  refine ⟨(param_anchor _ _ _ _ _).mpr ?_,h⟩
  by_cases last:i+1=L.units.length
  · exact .inr (.inr (.inr (.inr (by simp [paramFirst,last]))))
  have next:i+1<L.units.length:=by omega
  by_cases low:key e.state≤thresholdAt T.vertices.length L.units (i+1)
  · exact .inr (.inr (.inl low))
  have nonneg:0≤thresholdAt T.vertices.length L.units (i+1):=by unfold thresholdAt;split <;> omega
  have kp:1≤(key e.state).toNat:=by omega
  have kn:(key e.state).toNat≤C:=by omega
  let sch:=layoutSchedule T.vertices.length L
  obtain ⟨u,ur,uw,_,_⟩:=layout_schedule_fields T.vertices.length L i hi
  have th:=actual_threshold_exact T.vertices.length L i u hi ur
  have bound:(key e.state).toNat≤u.T+3*u.w:=by omega
  have pf:=end_stock_after_natural C (key e.state).toNat sch kp kn i
    (by simpa [sch,layout_schedule_length] using next) u ur bound
  exact .inr (.inr (.inr (.inr (by unfold paramFirst;apply decide_eq_true;right;change 0<endForStock C sch (i+1) (key e.state).toNat;omega))))

theorem site_anchor_closed {T:RootedTree} {s B i j:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e old:Entry}
    (C:Nat) (hc:C≤T.vertices.length) (eq:L.rows=rows T s A) (vs:T.valid s) (va:ValidHoles T.cutTree A) (hi:i<L.units.length)
    (hj:j≤L.units.length) (jp:0<j)
    (endEq:endForStock C (layoutSchedule T.vertices.length L) i (key old.state).toNat=j)
    (same:key e.state=key old.state) (kp:1≤(key old.state).toNat)
    (h:Good T s A L.cuts B (L.offset+j,e)) (kcap:key e.state≤(C:Int)):
    paramReady T s A L C B j e:=by
  left
  refine ⟨(param_anchor _ _ _ _ _).mpr ?_,h⟩
  by_cases last:j=L.units.length
  · exact .inr (.inr (.inr (.inr (by simp [paramFirst,last]))))
  have next:j<L.units.length:=by omega
  have kn:(key old.state).toNat≤C:=by omega
  let sch:=layoutSchedule T.vertices.length L
  have pf:=end_stock_after_closed C (key old.state).toNat sch kp kn i j
    (by simpa [sch,layout_schedule_length] using hi) jp endEq (by simpa [sch,layout_schedule_length] using next)
  rw [←same] at pf
  exact .inr (.inr (.inr (.inr (by unfold paramFirst;apply decide_eq_true;right;change 0<endForStock C sch j (key e.state).toNat;omega))))

theorem site_anchor_debt {T:RootedTree} {s C B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e:Entry}
    (h:Good T s A L.cuts B (L.offset+i,e)) (b:e.state.b≤32):paramReady T s A L C B i e:=
  .inl ⟨(param_anchor _ _ _ _ _).mpr (.inr (.inr (.inr (.inl b)))),h⟩

theorem site_short_of_run {T:RootedTree} {s C B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e:Entry}
    (hi:i<L.units.length) (h:Short T s A L.cuts (paramPolicy T.vertices.length C L) B (L.offset+i,e)):
    ∃ n,AFHighClass.UnitShort e.state L.units[i] (L.units.drop (i+1)) L.terminal n∧e.cost+n+T.dep s≤B:=by
  obtain ⟨_,qs,w,c,tail,d,tr,zero,rows,stations,win,run,bound⟩:=h
  refine ⟨c+d,⟨qs,tail,w,c,d,?_,tr,zero,stations,?_,run,rfl⟩,by change e.cost+c+d+T.dep s≤B at bound;omega⟩
  · rw [AFSourceLayout.site_post L i (by omega),actual_unit_rows L i hi] at rows
    exact rows.symm
  · unfold paramPolicy AFSourceLayout.Layout.policy at win
    have h:L.offset+i-L.offset=i:=by omega
    simp only [h] at win
    rw [suffix_cons_units L i hi] at win
    exact win

#print axioms good_cap
#print axioms site_short
#print axioms site_anchor_small_growth
#print axioms site_anchor_closed
#print axioms site_anchor_debt
#print axioms site_short_of_run
end AFParamOrdinaryCover

