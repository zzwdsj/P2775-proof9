import AFUniversalResult
namespace AFParamReady
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows beforeAt afterAt thresholdAt)
open AFMain AFProgress AFMainLocal AFPrice AFPricePhysical AFStageGeometry AFStageNormalize
open AFStageNormalizeCover AFStageReady
abbrev Lab:=P2775Temporal.AFBridge.Label

def paramFirst (N C:Nat) (L:AFSourceLayout.Layout) (i:Nat) (k:Int):Bool:=
  decide (i=L.units.length∨0<endForStock C (layoutSchedule N L) i k.toNat)
def paramPolicy (N C:Nat) (L:AFSourceLayout.Layout):AFProgress.Policy:=L.policy N (paramFirst N C L)
def paramReady (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (C B i:Nat) (e:Entry):Prop:=
  Ready T s A L.cuts (paramPolicy T.vertices.length C L) B (L.offset+i,e)

theorem param_anchor (N C:Nat) (L:AFSourceLayout.Layout) (i:Nat) (e:Entry):
    Anchor (paramPolicy N C L) L.cuts (L.offset+i,e) ↔
      L.offset+i=0∨L.offset+i=L.cuts.count∨key e.state≤thresholdAt N L.units i∨
      e.state.b≤32∨paramFirst N C L i (key e.state)=true:=by
  unfold Anchor paramPolicy AFSourceLayout.Layout.policy
  have h:L.offset+i-L.offset=i:=by omega
  simp [key,h]

theorem site_ready_keep {T:RootedTree} {s B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} (C:Nat) (hc:C≤T.vertices.length) (hi:i<L.units.length)
    (v:Lab) (kcap:key v.v≤(C:Int))
    (h:paramReady T s A L C B i (asEntry v)):
    ordinaryKeep C (layoutSchedule T.vertices.length L) (layoutWins L) i v=true:=by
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
  change (smallStock sched i v || decide (0<(if smallStock sched i v then 0 else endForStock C sched i (key v.v).toNat)) ||
    decide (v.v.b≤(32+(layoutWins L).getD i 0:Nat)))=true
  by_cases small:smallStock sched i v=true
  · simp [small]
  · have smallF:smallStock sched i v=false:=Bool.eq_false_iff.mpr small
    simp only [smallF,Bool.false_eq_true,if_false,Bool.false_or, Bool.or_eq_true,decide_eq_true_eq]
    rcases h with ⟨anchor,good⟩|short
    · rw [param_anchor] at anchor
      rcases anchor with z|z|z|z|z
      · have iz:i=0:=by omega
        subst i
        have ht:thresholdAt N L.units 0=N:=by simp [thresholdAt]
        exact False.elim (small (sm.mpr (by rw [ht];omega)))
      · rw [AFSourceLayout.site_count] at z
        omega
      · exact False.elim (small (sm.mpr z))
      · exact .inr (by change v.v.b≤32 at z;omega)
      · unfold paramFirst at z
        simp only [decide_eq_true_eq] at z
        exact .inl (by change i=L.units.length∨0<endForStock C sched i (key v.v).toNat at z;exact z.resolve_left (by omega))
    · have sh:=short_band short
      unfold AFOrdinaryShort.ordinaryKeep at sh
      change key v.v≤(paramPolicy N C L).threshold (L.offset+i)∨
        (paramPolicy N C L).blockFirst (L.offset+i) (key v.v)=true∨
        v.v.b≤32+((AFSelection.Actual.fullPriceList ((paramPolicy N C L).position (L.offset+i))
          ((paramPolicy N C L).window (L.offset+i))).length:Int) at sh
      have hsub:L.offset+i-L.offset=i:=by omega
      unfold paramPolicy AFSourceLayout.Layout.policy at sh
      simp only [hsub] at sh
      rcases sh with h|h|h
      · exact False.elim (small (sm.mpr h))
      · unfold paramFirst at h
        simp only [decide_eq_true_eq] at h
        exact .inl (h.resolve_left (by omega))
      · right
        rw [source_win_length L i hi] at h
        omega


theorem pre_stage_cover {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (hc:C≤T.vertices.length) (i:Nat) (hi:i<L.units.length)
    (f q:List Lab) (fc:trimCap C f) (qc:trimCap C q)
    (opt:AFGlobal.PhysicalOpt T s A B)
    (real:∀ v∈(if i=0 then f else q++f),RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units i) (asEntry v))
    (good:∃ v∈(if i=0 then f else q++f),paramReady T s A L C B i (asEntry v)):
    ∃ v∈keptStage C (layoutSchedule T.vertices.length L) (layoutWins L) i f q,
      paramReady T s A L C B i (asEntry v):=by
  let xs:List Lab:=if i=0 then f else q++f
  have real':∀ v∈xs.map asEntry,Real T s A L.cuts (L.offset+i,v):=by
    intro v vm
    obtain ⟨l,lm,rfl⟩:=List.mem_map.mp vm
    exact (site_real T s A L i (by omega) _).mpr (real l lm)
  obtain ⟨v,vm,vr⟩:=good
  have gg:∃ e∈xs.map asEntry,Ready T s A L.cuts (L.policy T.vertices.length (paramFirst T.vertices.length C L)) B (L.offset+i,e):=
    ⟨asEntry v,List.mem_map.mpr ⟨v,vm,rfl⟩,vr⟩
  obtain ⟨e,em,er⟩:=AFSourceLayout.layout_norm_cover L (paramFirst T.vertices.length C L) eq
     vs ns va ha opt real' gg
  rw [←pre_stage_entries C L i hi f q fc qc] at em
  obtain ⟨z,zm,rfl⟩:=List.mem_map.mp em
  have hcap:=pre_stage_cap C i f q fc qc z zm
  have keep:=site_ready_keep C hc hi z hcap.2.1 er
  exact ⟨z,List.mem_filter.mpr ⟨zm,keep⟩,er⟩

#print axioms site_ready_keep
#print axioms pre_stage_cover
end AFParamReady

