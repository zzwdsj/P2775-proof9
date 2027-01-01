import AFStageReady
namespace AFStageNormalizeCover
open P2775Temporal P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFMain AFProgress AFMainLocal AFPrice AFPricePhysical AFStageNormalize AFStageReady
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem pre_stage_entries (n:Nat) (L:AFSourceLayout.Layout) (i:Nat) (hi:i<L.units.length)
    (f q:List Lab) (fc:trimCap n f) (qc:trimCap n q):
    (preStage n i f q).map asEntry=
      L.normalizeAt (L.offset+i) ((if i=0 then f else q++f).map asEntry):=by
  by_cases h:i=0
  · subst i
    simp [preStage,AFSourceLayout.Layout.normalizeAt]
  · unfold preStage AFSourceLayout.Layout.normalizeAt
    rw [if_neg h]
    have ht:L.station (L.offset+i)∧L.offset<L.offset+i:=by
      unfold AFSourceLayout.Layout.station
      omega
    rw [if_pos ht]
    have cap:trimCap n (compress (q++f)):=by
      intro v vm
      rcases List.mem_append.mp (compress_sound vm) with h|h
      · exact qc v h
      · exact fc v h
    rw [trim_entries n _ cap,if_neg h,directory_entries]

theorem pre_stage_cover {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (i:Nat) (hi:i<L.units.length)
    (f q:List Lab) (fc:trimCap T.vertices.length f) (qc:trimCap T.vertices.length q)
    (opt:AFGlobal.PhysicalOpt T s A B)
    (real:∀ v∈(if i=0 then f else q++f),RealEntry T s A (AFZeroSmall.beforeAt L.leading L.units i) (asEntry v))
    (good:∃ v∈(if i=0 then f else q++f),siteReady T s A L B i (asEntry v)):
    ∃ v∈keptStage T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) i f q,
      siteReady T s A L B i (asEntry v):=by
  let xs:List Lab:=if i=0 then f else q++f
  have real':∀ v∈xs.map asEntry,Real T s A L.cuts (L.offset+i,v):=by
    intro v vm
    obtain ⟨l,lm,rfl⟩:=List.mem_map.mp vm
    exact (site_real T s A L i (by omega) _).mpr (real l lm)
  obtain ⟨v,vm,vr⟩:=good
  have gg:∃ e∈xs.map asEntry,Ready T s A L.cuts (L.policy T.vertices.length (first T.vertices.length L)) B (L.offset+i,e):=
    ⟨asEntry v,List.mem_map.mpr ⟨v,vm,rfl⟩,vr⟩
  obtain ⟨e,em,er⟩:=AFSourceLayout.layout_norm_cover L (first T.vertices.length L) eq
     vs ns va ha opt real' gg
  rw [←pre_stage_entries T.vertices.length L i hi f q fc qc] at em
  obtain ⟨z,zm,rfl⟩:=List.mem_map.mp em
  have hcap:=pre_stage_cap T.vertices.length i f q fc qc z zm
  have keep:=site_ready_keep hi z hcap.2.1 er
  exact ⟨z,List.mem_filter.mpr ⟨zm,keep⟩,er⟩
#print axioms pre_stage_entries
#print axioms pre_stage_cover
end AFStageNormalizeCover
