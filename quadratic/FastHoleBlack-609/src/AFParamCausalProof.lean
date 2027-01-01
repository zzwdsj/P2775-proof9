import AFParamProgress
import AFParamWriteSound
namespace AFParamCausalProof
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFPhysicalBatch AFMainLocal AFStageCausal
open AFZeroSmall (beforeAt)
abbrev Lab:=P2775Temporal.AFBridge.Label
abbrev E:=AFParamReady.paramReady
def ReadyAt (C:Nat) (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (B i:Nat) (f:List Lab) (ws:List Bridge.Write):Prop:=
  (∃ v∈f,E T s A L C B i (asEntry v))∨(∃ w∈ws,i≤w.dst∧E T s A L C B w.dst (entry w.state))
structure LocalSound (C:Nat) (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (i:Nat)
    (e:StageEvent) :Prop where
  outputReal : LabelReal T s A L (i+1) e.out
  writesReal : WritesReal T s A L (computedWrites C (layoutSchedule T.vertices.length L) [e]
      (AFParameterGeometry.geometry C L))
  outputCap : trimCap C e.out
  writesCap : WritesCap C (computedWrites C (layoutSchedule T.vertices.length L) [e]
      (AFParameterGeometry.geometry C L))

structure LocalStage (C:Nat) (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (B i:Nat)
    (f:List Lab) (ws:List Bridge.Write) (e:StageEvent) extends LocalSound C T s A L i e :Prop where
  progress : (∃ v∈f++readInbox ws i,E T s A L C B i (asEntry v))→
    ReadyAt C T s A L B (i+1) e.out
      (computedWrites C (layoutSchedule T.vertices.length L) [e]
        (AFParameterGeometry.geometry C L))

theorem ready_advance {T:RootedTree} {s C B i:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    {f:List Lab} {ws:List Bridge.Write} {e:StageEvent}
    (loc:LocalStage C T s A L B i f ws e) (g:ReadyAt C T s A L B i f ws):
    ReadyAt C T s A L B (i+1) e.out
      (ws++computedWrites C (layoutSchedule T.vertices.length L) [e]
        (AFParameterGeometry.geometry C L)):=by
  have extend:∀ g:ReadyAt C T s A L B (i+1) e.out
      (computedWrites C (layoutSchedule T.vertices.length L) [e]
        (AFParameterGeometry.geometry C L)),
      ReadyAt C T s A L B (i+1) e.out
        (ws++computedWrites C (layoutSchedule T.vertices.length L) [e]
        (AFParameterGeometry.geometry C L)):=by
    intro g
    rcases g with h|⟨w,wm,lt,h⟩
    · exact .inl h
    · exact .inr ⟨w,List.mem_append.mpr (.inr wm),lt,h⟩
  rcases g with ⟨v,vm,vr⟩|⟨w,wm,wd,wr⟩
  · exact extend (loc.progress ⟨v,List.mem_append.mpr (.inl vm),vr⟩)
  · by_cases late:i<w.dst
    · exact .inr ⟨w,List.mem_append.mpr (.inl wm),by omega,wr⟩
    · have eq:w.dst=i:=by omega
      have hm:decodeWrite w∈readInbox ws i:=(inbox_members _ _ _).mpr ⟨w,wm,eq,rfl⟩
      exact extend (loc.progress ⟨decodeWrite w,List.mem_append.mpr (.inr hm),by rwa [decode_entry,←eq]⟩)

theorem causal_verify {T:RootedTree} {s C B:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    (allowed:List StageEvent) (i:Nat) (as:List SiteArgs) (f:List Lab) (ws:List Bridge.Write)
    (len:i+as.length=L.units.length)
    (subset:∀ e∈causalEvents C (layoutSchedule T.vertices.length L) (layoutWins L)
        (AFParameterGeometry.geometry C L) i as f ws,e∈allowed)
    (loc:∀ j<L.units.length,∀ (a:SiteArgs) (f:List Lab) (ws:List Bridge.Write),
      let e:=exactStageRecord C (layoutSchedule T.vertices.length L) (layoutWins L) j a f (readInbox ws j)
      e∈allowed→(j=0→ws=[])→LabelReal T s A L j f→WritesReal T s A L ws→trimCap C f→WritesCap C ws→LocalStage C T s A L B j f ws e)
    (zero:i=0→ws=[])
    (fr:LabelReal T s A L i f) (wr:WritesReal T s A L ws)
    (fc:trimCap C f) (wc:WritesCap C ws)
    (ready:ReadyAt C T s A L B i f ws):
    let final:=causalFinalPair C (layoutSchedule T.vertices.length L) (layoutWins L)
          (AFParameterGeometry.geometry C L) i as f ws
    LabelReal T s A L L.units.length final.1∧WritesReal T s A L final.2∧
      ReadyAt C T s A L B L.units.length final.1 final.2:=by
  induction as generalizing i f ws with
  | nil=>
    have h:i=L.units.length:=by simp at len;exact len
    subst i
    exact ⟨fr,wr,ready⟩
  | cons a as ih=>
    let e:=exactStageRecord C (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)
    let writes:=computedWrites C (layoutSchedule T.vertices.length L) [e]
          (AFParameterGeometry.geometry C L)
    have h:i<L.units.length:=by simp at len;omega
    have em:e∈allowed:=subset e (by simp [causalEvents,runCausalExact,e])
    have lc:=loc i h a f ws em zero fr wr fc wc
    have wreal:WritesReal T s A L (ws++writes):=by
      intro w wm
      rcases List.mem_append.mp wm with old|new
      · exact wr w old
      · exact lc.writesReal w new
    have sub:∀ e'∈causalEvents C (layoutSchedule T.vertices.length L) (layoutWins L)
        (AFParameterGeometry.geometry C L) (i+1) as e.out (ws++writes),e'∈allowed:=by
      intro z zm
      exact subset z (by change z∈e::causalEvents _ _ _ _ _ _ _ _;exact List.mem_cons_of_mem _ zm)
    have wcap:WritesCap C (ws++writes):=by
      intro w wm
      rcases List.mem_append.mp wm with old|new
      · exact wc w old
      · exact lc.writesCap w new
    exact ih (i+1) e.out (ws++writes) (by simp at len;omega) sub
      (by intro h;omega) lc.outputReal wreal lc.outputCap wcap (ready_advance lc ready)

theorem causal_sound {T:RootedTree} {s C:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    (allowed:List StageEvent) (i:Nat) (as:List SiteArgs) (f:List Lab) (ws:List Bridge.Write)
    (len:i+as.length=L.units.length)
    (subset:∀ e∈causalEvents C (layoutSchedule T.vertices.length L) (layoutWins L)
        (AFParameterGeometry.geometry C L) i as f ws,e∈allowed)
    (loc:∀ j<L.units.length,∀ (a:SiteArgs) (f:List Lab) (ws:List Bridge.Write),
      let e:=exactStageRecord C (layoutSchedule T.vertices.length L) (layoutWins L) j a f (readInbox ws j)
      e∈allowed→(j=0→ws=[])→LabelReal T s A L j f→WritesReal T s A L ws→trimCap C f→WritesCap C ws→LocalSound C T s A L j e)
    (zero:i=0→ws=[])
    (fr:LabelReal T s A L i f) (wr:WritesReal T s A L ws)
    (fc:trimCap C f) (wc:WritesCap C ws)
: 
    let final:=causalFinalPair C (layoutSchedule T.vertices.length L) (layoutWins L)
          (AFParameterGeometry.geometry C L) i as f ws
    LabelReal T s A L L.units.length final.1∧WritesReal T s A L final.2:=by
  induction as generalizing i f ws with
  | nil=>
    have h:i=L.units.length:=by simp at len;exact len
    subst i
    exact ⟨fr,wr⟩
  | cons a as ih=>
    let e:=exactStageRecord C (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)
    let writes:=computedWrites C (layoutSchedule T.vertices.length L) [e]
          (AFParameterGeometry.geometry C L)
    have h:i<L.units.length:=by simp at len;omega
    have em:e∈allowed:=subset e (by simp [causalEvents,runCausalExact,e])
    have lc:=loc i h a f ws em zero fr wr fc wc
    have wreal:WritesReal T s A L (ws++writes):=by
      intro w wm
      rcases List.mem_append.mp wm with old|new
      · exact wr w old
      · exact lc.writesReal w new
    have sub:∀ e'∈causalEvents C (layoutSchedule T.vertices.length L) (layoutWins L)
        (AFParameterGeometry.geometry C L) (i+1) as e.out (ws++writes),e'∈allowed:=by
      intro z zm
      exact subset z (by change z∈e::causalEvents _ _ _ _ _ _ _ _;exact List.mem_cons_of_mem _ zm)
    have wcap:WritesCap C (ws++writes):=by
      intro w wm
      rcases List.mem_append.mp wm with old|new
      · exact wc w old
      · exact lc.writesCap w new
    exact ih (i+1) e.out (ws++writes) (by simp at len;omega) sub
      (by intro h;omega) lc.outputReal wreal lc.outputCap wcap

theorem ready_final {T:RootedTree} {s C B:Nat} {A:Holes} {L:AFSourceLayout.Layout} {f:List Lab} {ws:List Bridge.Write}
    (wr:WritesReal T s A L ws) (g:ReadyAt C T s A L B L.units.length f ws):
    ∃ v∈f++readInbox ws L.units.length,E T s A L C B L.units.length (asEntry v):=by
  rcases g with ⟨v,vm,vr⟩|⟨w,wm,lt,wr'⟩
  · exact ⟨v,List.mem_append.mpr (.inl vm),vr⟩
  · have hi: w.dst=L.units.length:=by have h:=(wr w wm).1;omega
    have hm:decodeWrite w∈readInbox ws L.units.length:=(inbox_members _ _ _).mpr ⟨w,wm,hi,rfl⟩
    exact ⟨decodeWrite w,List.mem_append.mpr (.inr hm),by rwa [decode_entry,←hi]⟩

#print axioms ready_advance
#print axioms causal_verify
#print axioms causal_sound
#print axioms ready_final
end AFParamCausalProof

