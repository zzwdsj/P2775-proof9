import AFStageCausal
import AFStageOrdinaryCover
import AFActualFinish
namespace AFStageGlobal
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFMain AFProgress AFPrice AFPricePhysical AFPhysicalBatch AFStageReady AFStageCausal AFStageNormalizeCover
open AFMainLocal (asEntry)
open AFZeroSmall (beforeAt afterAt)
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem source_local_sound {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (i:Nat) (hi:i<L.units.length) (a:SiteArgs) (f:List Lab) (ws:List Bridge.Write)
    (fr:LabelReal T s A L i f) (wr:WritesReal T s A L ws)
    (em:exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)∈exactSourceEvents G s A L):
    let e:=exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)
    LocalSound T s A L i e:=by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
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
  have ev:=(exact_source_valid G vs ns va ha nmax L eq).2.2 e em
  have words:∀ v∈e.kept,Bridge.Word v.c:=ev.2.2.2.1
  have cost:=source_event_cost G vs ns va ha nmax L eq e em
  have nonneg:∀ v∈e.kept,0≤v.c:=fun v vm=>(cost v vm).1
  have ctx:=source_event_ordinary G vs ns va ha nmax L eq e em
  have writes:=all_writes_cap (wins:=wins) (geometry:=geom) e ev.1 words
        (fun t tm=>geometry_from_slice_good n wins t (layoutSlice L t) (layout_slice_geom vs va nmax L eq t tm))
        (fun t _ j _ _=>layout_slice_capacity vs va L eq t j)
        (fun t _ d hd=>geometry_from_slice_last t (layoutSlice L t) d hd)
  refine ⟨?_,?_,ev.2.2.1,writes.1⟩
  · intro z zm
    rw [ctx.2] at zm
    exact AFStageOrdinaryCover.ordinary_unit_real hi ctx.1 real z zm
  · intro w wm
    have z:=AFStageSound.active_writes_real vs va nmax L eq e hi valid words nonneg real w wm
    exact z.2

theorem source_local_stage {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (opt:AFGlobal.PhysicalOpt T s A B)
    (i:Nat) (hi:i<L.units.length) (a:SiteArgs) (f:List Lab) (ws:List Bridge.Write)
    (fr:LabelReal T s A L i f) (wr:WritesReal T s A L ws)
    (fc:trimCap T.vertices.length f) (wc:WritesCap T.vertices.length ws) (zero:i=0→ws=[])
    (em:exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)∈exactSourceEvents G s A L):
    let e:=exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)
    LocalStage T s A L B i f ws e:=by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let q:=readInbox ws i
  let e:=exactStageRecord n xs wins i a f q
  have qr:=read_real wr (i:=i)
  have qc:=read_cap wc (i:=i)
  have real:∀ v∈e.kept,RealEntry T s A (beforeAt L.leading L.units i) (asEntry v):=by
    intro v vm
    change v∈keptStage n xs wins i f q at vm
    have pre:v∈preStage n i f q:=(List.mem_filter.mp vm).1
    unfold preStage at pre
    split at pre
    · exact fr v pre
    · have m:=compress_sound (List.mem_filter.mp pre).1
      rcases List.mem_append.mp m with m|m
      · exact qr v m
      · exact fr v m
  have ev:=(exact_source_valid G vs ns va ha nmax L eq).2.2 e em
  have words:∀ v∈e.kept,Bridge.Word v.c:=ev.2.2.2.1
  have cost:=source_event_cost G vs ns va ha nmax L eq e em
  have nonneg:∀ v∈e.kept,0≤v.c:=fun v vm=>(cost v vm).1
  have ctx:=source_event_ordinary G vs ns va ha nmax L eq e em
  refine ⟨source_local_sound G vs ns va ha nmax L eq i hi a f ws fr wr em,?_⟩
  intro h
  have hreal:∀ v∈(if i=0 then f else q++f),RealEntry T s A (beforeAt L.leading L.units i) (asEntry v):=by
    intro v vm
    split at vm
    · exact fr v vm
    · rcases List.mem_append.mp vm with m|m
      · exact qr v m
      · exact fr v m
  have hg:∃ v∈(if i=0 then f else q++f),siteReady T s A L B i (asEntry v):=by
    obtain ⟨v,m,ready⟩:=h
    change v∈f++q at m
    refine ⟨v,?_,ready⟩
    by_cases i0:i=0
    · have e0:=zero i0
      have q0:q=[]:=by simp [q,e0,readInbox]
      simp [i0,q0] at m ⊢
      exact m
    · simp [i0]
      rcases List.mem_append.mp m with m|m
      · exact .inr m
      · exact .inl m
  obtain ⟨v,vm,ready⟩:=pre_stage_cover vs ns va ha L eq i hi f q fc qc opt hreal hg
  have vm':v∈e.kept:=vm
  have pp:=AFStageOrdinaryCover.ordinary_progress vs ns va ha nmax L eq e hi _ ctx.1 words nonneg real v vm' opt ready
  rcases pp with ⟨z,zm,zg⟩|⟨z,zm,lt,bound,zg⟩
  · exact .inl ⟨z,by rw [ctx.2];exact zm,zg⟩
  · exact .inr ⟨z,zm,by change i<z.dst at lt;omega,zg⟩

#print axioms source_local_sound
#print axioms source_local_stage
end AFStageGlobal
