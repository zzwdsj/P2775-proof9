import AFStageNormalize
namespace AFStageReady
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows beforeAt afterAt thresholdAt)
open AFMain AFProgress AFMainLocal AFPrice AFPricePhysical AFStageGeometry AFStageNormalize
abbrev Lab:=P2775Temporal.AFBridge.Label

def first (N:Nat) (L:AFSourceLayout.Layout) (i:Nat) (k:Int):Bool:=
  decide (i=L.units.length∨0<endForStock N (layoutSchedule N L) i k.toNat)

def policy (N:Nat) (L:AFSourceLayout.Layout):AFProgress.Policy:=L.policy N (first N L)

def siteReady (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (B i:Nat) (e:Entry):Prop:=
    Ready T s A L.cuts (policy T.vertices.length L) B (L.offset+i,e)

theorem site_real (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (i:Nat) (hi:i≤L.units.length) (e:Entry):
    Real T s A L.cuts (L.offset+i,e)↔RealEntry T s A (beforeAt L.leading L.units i) e:=by
  unfold Real
  simp only [Prod.fst,Prod.snd,AFSourceLayout.site_prefix L i hi,AFSourceLayout.site_count]
  exact and_iff_right (by omega)

theorem site_good (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (B i:Nat) (hi:i≤L.units.length) (e:Entry):
    AFMain.Good T s A L.cuts B (L.offset+i,e)↔
    RealEntry T s A (beforeAt L.leading L.units i) e ∧
      ∃ n,Run e.state (afterAt L.units L.terminal i) n∧e.cost+n+T.dep s≤B:=by
  unfold AFMain.Good
  rw [site_real T s A L i hi e]
  simp [AFSourceLayout.site_post L i hi]

theorem site_anchor (N:Nat) (L:AFSourceLayout.Layout) (i:Nat) (e:Entry):
    Anchor (policy N L) L.cuts (L.offset+i,e)↔
      L.offset+i=0∨L.offset+i=L.cuts.count∨key e.state≤thresholdAt N L.units i∨
      e.state.b≤32∨first N L i (key e.state)=true:=by
  unfold Anchor policy AFSourceLayout.Layout.policy
  have h:L.offset+i-L.offset=i:=by omega
  simp [key,h]

theorem terminal_ready {T:RootedTree} {s B:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e:Entry}
    (h:RealEntry T s A (beforeAt L.leading L.units L.units.length) e)
    {n:Int} (g:Run e.state [L.terminal] n) (bound:e.cost+n+T.dep s≤B):
    siteReady T s A L B L.units.length e:=by
  left
  refine ⟨(site_anchor _ _ _ _).mpr (.inr (.inr (.inr (.inr (by simp [first]))))),?_⟩
  apply (site_good T s A L B _ (by omega) e).mpr
  exact ⟨h,n,by simpa [afterAt] using g,bound⟩

theorem site_short {T:RootedTree} {s B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e:Entry}
    (hi:i<L.units.length)
    (h:RealEntry T s A (beforeAt L.leading L.units i) e)
    {n:Int} (g:AFHighClass.UnitShort e.state L.units[i] (L.units.drop (i+1)) L.terminal n)
    (bound:e.cost+n+T.dep s≤B):siteReady T s A L B i e:=by
  right
  obtain ⟨qs,tail,w,c,d,rows,trace,zero,stations,window,run,cost⟩:=g
  refine ⟨(site_real T s A L i (by omega) e).mpr h,qs,w,c,tail,d,trace,zero,?_,stations,?_,run,by change e.cost+c+d+T.dep s≤B;omega⟩
  · rw [AFSourceLayout.site_post L i (by omega),afterAt,AFStageHighCover.suffix_cons_units L i hi]
    exact rows.symm
  · unfold policy AFSourceLayout.Layout.policy
    simp only [Nat.add_sub_cancel_left]
    rw [AFStageHighCover.suffix_cons_units L i hi]
    exact window

theorem full_length_position (rs:List Layer) (p q:Int):
    (AFSelection.Actual.fullPriceList p rs).length=(AFSelection.Actual.fullPriceList q rs).length:=by
  induction rs generalizing p q with
  | nil=>rfl
  | cons r rs ih=>
    unfold AFSelection.Actual.fullPriceList
    simp only [AFSelection.Actual.supplyStream,List.length_map,List.length_append,AFSelection.Actual.allSupply]
    cases h:r.realHole <;> simp [h]
    all_goals simpa [AFSelection.Actual.fullPriceList] using ih (p+1) (q+1)

theorem source_win_length (L:AFSourceLayout.Layout) (i:Nat) (hi:i<L.units.length) (p:Int):
    (AFSelection.Actual.fullPriceList p (layerRows ((L.units.drop i).take 6))).length=(layoutWins L).getD i 0:=by
  have h:=layout_window_exact L 0 L.units.length i (by omega) (by omega)
  simp only [List.drop_zero,Nat.sub_zero,Nat.zero_add] at h
  rw [←h]
  change _=(Rows.window (Rows.stations (sourceSlice L.units L.terminal L.units.length)) i
    (if i=L.units.length then 0 else min 6 (L.units.length-i))).length
  rw [if_neg (by omega)]
  have per:=source_window_perm L.units L.terminal L.units.length i (min 6 (L.units.length-i)) (by omega) L.unitsReal
  rw [per.length_eq,full_length_position _ p (sourcePos L.units i)]
  have hcut:(L.units.drop i).take 6=(L.units.drop i).take (min 6 (L.units.length-i)):=by
    by_cases h:6≤L.units.length-i
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega)]
      rw [List.take_of_length_le (by simp;omega),List.take_of_length_le (by simp)]
  rw [hcut]

theorem site_ready_keep {T:RootedTree} {s B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} (hi:i<L.units.length)
    (v:Lab) (kcap:key v.v≤(T.vertices.length:Int))
    (h:siteReady T s A L B i (asEntry v)):
    ordinaryKeep T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) i v=true:=by
  let N:=T.vertices.length
  let sched:=layoutSchedule N L
  have i0:i<sched.length:=by simpa [sched,layout_schedule_length] using hi
  obtain ⟨u,hget,_,_,_⟩:=layout_schedule_fields N L i hi
  have th:=actual_threshold_exact N L i u hi hget
  have sm:smallStock sched i v=true↔key v.v≤thresholdAt N L.units i:=by
    unfold smallStock
    change decide (key v.v≤((layoutSchedule N L).map SchedUnit.T).getD i 0)=true↔_
    simp [List.getD,hget,th]
  unfold ordinaryKeep stageEnd
  change (smallStock sched i v || decide (0<(if smallStock sched i v then 0 else endForStock N sched i (key v.v).toNat)) ||
    decide (v.v.b≤(32+(layoutWins L).getD i 0:Nat)))=true
  by_cases small:smallStock sched i v=true
  · simp [small]
  · have smallF:smallStock sched i v=false:=Bool.eq_false_iff.mpr small
    simp only [smallF,Bool.false_eq_true,if_false,Bool.false_or, Bool.or_eq_true,decide_eq_true_eq]
    rcases h with ⟨anchor,good⟩|short
    · rw [site_anchor] at anchor
      rcases anchor with z|z|z|z|z
      · have iz:i=0:=by omega
        subst i
        have ht:thresholdAt N L.units 0=N:=by simp [thresholdAt]
        exact False.elim (small (sm.mpr (by rw [ht];exact kcap)))
      · rw [AFSourceLayout.site_count] at z
        omega
      · exact False.elim (small (sm.mpr z))
      · exact .inr (by change v.v.b≤32 at z;omega)
      · unfold first at z
        simp only [decide_eq_true_eq] at z
        exact .inl (by change i=L.units.length∨0<endForStock N sched i (key v.v).toNat at z;exact z.resolve_left (by omega))
    · have sh:=short_band short
      unfold AFOrdinaryShort.ordinaryKeep at sh
      change key v.v≤(policy N L).threshold (L.offset+i)∨
        (policy N L).blockFirst (L.offset+i) (key v.v)=true∨
        v.v.b≤32+((AFSelection.Actual.fullPriceList ((policy N L).position (L.offset+i))
          ((policy N L).window (L.offset+i))).length:Int) at sh
      have hsub:L.offset+i-L.offset=i:=by omega
      unfold policy AFSourceLayout.Layout.policy at sh
      simp only [hsub] at sh
      rcases sh with h|h|h
      · exact False.elim (small (sm.mpr h))
      · unfold first at h
        simp only [decide_eq_true_eq] at h
        exact .inl (h.resolve_left (by omega))
      · right
        rw [source_win_length L i hi] at h
        omega

#print axioms full_length_position
#print axioms source_win_length
#print axioms site_ready_keep
#print axioms site_real
#print axioms site_good
#print axioms site_anchor
#print axioms terminal_ready
#print axioms site_short
end AFStageReady
