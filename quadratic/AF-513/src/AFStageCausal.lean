import AFStageSound
import AFSourceCausalFinal
namespace AFStageCausal
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFPhysicalBatch AFStageReady
open AFMainLocal (asEntry)
open AFZeroSmall (beforeAt)
abbrev Lab:=P2775Temporal.AFBridge.Label
abbrev E:=AFStageReady.siteReady

def LabelReal (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (i:Nat) (f:List Lab):Prop:=
    ∀ v∈f,RealEntry T s A (beforeAt L.leading L.units i) (asEntry v)
def WritesReal (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (ws:List Bridge.Write):Prop:=
    ∀ w∈ws,w.dst≤L.units.length∧RealEntry T s A (beforeAt L.leading L.units w.dst) (entry w.state)
def ReadyAt (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (B i:Nat) (f:List Lab) (ws:List Bridge.Write):Prop:=
    (∃ v∈f,E T s A L B i (asEntry v))∨(∃ w∈ws,i≤w.dst∧E T s A L B w.dst (entry w.state))

theorem decode_entry (w:Bridge.Write):asEntry (decodeWrite w)=entry w.state:=rfl
theorem read_real {T:RootedTree} {s:Nat} {A:Holes} {L:AFSourceLayout.Layout} {i:Nat} {ws:List Bridge.Write}
    (h:WritesReal T s A L ws):LabelReal T s A L i (readInbox ws i):=by
  intro v vm
  obtain ⟨w,hm,eq,rfl⟩:=(inbox_members ws i v).mp vm
  rw [decode_entry,←eq]
  exact (h w hm).2

def WritesCap (n:Nat) (ws:List Bridge.Write):Prop:=
    ∀ w∈ws,Valid (decodeWrite w).v∧key (decodeWrite w).v≤(n:Int)∧(decodeWrite w).v.b≤(n:Int)

theorem read_cap {n:Nat} {i:Nat} {ws:List Bridge.Write} (h:WritesCap n ws):
    trimCap n (readInbox ws i):=by
  intro v vm
  obtain ⟨w,wm,_,rfl⟩:=(inbox_members ws i v).mp vm
  exact h w wm

structure LocalSound (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (i:Nat)
    (e:StageEvent) :Prop where
  outputReal : LabelReal T s A L (i+1) e.out
  writesReal : WritesReal T s A L (computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
      (fun t=>geometryFromSlice t (layoutSlice L t)))
  outputCap : trimCap T.vertices.length e.out
  writesCap : WritesCap T.vertices.length (computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
      (fun t=>geometryFromSlice t (layoutSlice L t)))

structure LocalStage (T:RootedTree) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (B i:Nat)
    (f:List Lab) (ws:List Bridge.Write) (e:StageEvent) extends LocalSound T s A L i e :Prop where
  progress : (∃ v∈f++readInbox ws i,E T s A L B i (asEntry v))→
    ReadyAt T s A L B (i+1) e.out
      (computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
        (fun t=>geometryFromSlice t (layoutSlice L t)))

theorem ready_advance {T:RootedTree} {s B i:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    {f:List Lab} {ws:List Bridge.Write} {e:StageEvent}
    (loc:LocalStage T s A L B i f ws e) (g:ReadyAt T s A L B i f ws):
    ReadyAt T s A L B (i+1) e.out
      (ws++computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
        (fun t=>geometryFromSlice t (layoutSlice L t))):=by
  have extend:∀ g:ReadyAt T s A L B (i+1) e.out
      (computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
        (fun t=>geometryFromSlice t (layoutSlice L t))),
      ReadyAt T s A L B (i+1) e.out
        (ws++computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
        (fun t=>geometryFromSlice t (layoutSlice L t))):=by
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

theorem causal_verify {T:RootedTree} {s B:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    (allowed:List StageEvent) (i:Nat) (as:List SiteArgs) (f:List Lab) (ws:List Bridge.Write)
    (len:i+as.length=L.units.length)
    (subset:∀ e∈causalEvents T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
        (fun t=>geometryFromSlice t (layoutSlice L t)) i as f ws,e∈allowed)
    (loc:∀ j<L.units.length,∀ (a:SiteArgs) (f:List Lab) (ws:List Bridge.Write),
      let e:=exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) j a f (readInbox ws j)
      e∈allowed→(j=0→ws=[])→LabelReal T s A L j f→WritesReal T s A L ws→trimCap T.vertices.length f→WritesCap T.vertices.length ws→LocalStage T s A L B j f ws e)
    (zero:i=0→ws=[])
    (fr:LabelReal T s A L i f) (wr:WritesReal T s A L ws)
    (fc:trimCap T.vertices.length f) (wc:WritesCap T.vertices.length ws)
    (ready:ReadyAt T s A L B i f ws):
    let final:=causalFinalPair T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
          (fun t=>geometryFromSlice t (layoutSlice L t)) i as f ws
    LabelReal T s A L L.units.length final.1∧WritesReal T s A L final.2∧
      ReadyAt T s A L B L.units.length final.1 final.2:=by
  induction as generalizing i f ws with
  | nil=>
    have h:i=L.units.length:=by simp at len;exact len
    subst i
    exact ⟨fr,wr,ready⟩
  | cons a as ih=>
    let e:=exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)
    let writes:=computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
          (fun t=>geometryFromSlice t (layoutSlice L t))
    have h:i<L.units.length:=by simp at len;omega
    have em:e∈allowed:=subset e (by simp [causalEvents,runCausalExact,e])
    have lc:=loc i h a f ws em zero fr wr fc wc
    have wreal:WritesReal T s A L (ws++writes):=by
      intro w wm
      rcases List.mem_append.mp wm with old|new
      · exact wr w old
      · exact lc.writesReal w new
    have sub:∀ e'∈causalEvents T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
        (fun t=>geometryFromSlice t (layoutSlice L t)) (i+1) as e.out (ws++writes),e'∈allowed:=by
      intro z zm
      exact subset z (by change z∈e::causalEvents _ _ _ _ _ _ _ _;exact List.mem_cons_of_mem _ zm)
    have wcap:WritesCap T.vertices.length (ws++writes):=by
      intro w wm
      rcases List.mem_append.mp wm with old|new
      · exact wc w old
      · exact lc.writesCap w new
    exact ih (i+1) e.out (ws++writes) (by simp at len;omega) sub
      (by intro h;omega) lc.outputReal wreal lc.outputCap wcap (ready_advance lc ready)

theorem causal_sound {T:RootedTree} {s:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    (allowed:List StageEvent) (i:Nat) (as:List SiteArgs) (f:List Lab) (ws:List Bridge.Write)
    (len:i+as.length=L.units.length)
    (subset:∀ e∈causalEvents T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
        (fun t=>geometryFromSlice t (layoutSlice L t)) i as f ws,e∈allowed)
    (loc:∀ j<L.units.length,∀ (a:SiteArgs) (f:List Lab) (ws:List Bridge.Write),
      let e:=exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) j a f (readInbox ws j)
      e∈allowed→(j=0→ws=[])→LabelReal T s A L j f→WritesReal T s A L ws→trimCap T.vertices.length f→WritesCap T.vertices.length ws→LocalSound T s A L j e)
    (zero:i=0→ws=[])
    (fr:LabelReal T s A L i f) (wr:WritesReal T s A L ws)
    (fc:trimCap T.vertices.length f) (wc:WritesCap T.vertices.length ws)
: 
    let final:=causalFinalPair T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
          (fun t=>geometryFromSlice t (layoutSlice L t)) i as f ws
    LabelReal T s A L L.units.length final.1∧WritesReal T s A L final.2:=by
  induction as generalizing i f ws with
  | nil=>
    have h:i=L.units.length:=by simp at len;exact len
    subst i
    exact ⟨fr,wr⟩
  | cons a as ih=>
    let e:=exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)
    let writes:=computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
          (fun t=>geometryFromSlice t (layoutSlice L t))
    have h:i<L.units.length:=by simp at len;omega
    have em:e∈allowed:=subset e (by simp [causalEvents,runCausalExact,e])
    have lc:=loc i h a f ws em zero fr wr fc wc
    have wreal:WritesReal T s A L (ws++writes):=by
      intro w wm
      rcases List.mem_append.mp wm with old|new
      · exact wr w old
      · exact lc.writesReal w new
    have sub:∀ e'∈causalEvents T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
        (fun t=>geometryFromSlice t (layoutSlice L t)) (i+1) as e.out (ws++writes),e'∈allowed:=by
      intro z zm
      exact subset z (by change z∈e::causalEvents _ _ _ _ _ _ _ _;exact List.mem_cons_of_mem _ zm)
    have wcap:WritesCap T.vertices.length (ws++writes):=by
      intro w wm
      rcases List.mem_append.mp wm with old|new
      · exact wc w old
      · exact lc.writesCap w new
    exact ih (i+1) e.out (ws++writes) (by simp at len;omega) sub
      (by intro h;omega) lc.outputReal wreal lc.outputCap wcap

theorem ready_final {T:RootedTree} {s B:Nat} {A:Holes} {L:AFSourceLayout.Layout} {f:List Lab} {ws:List Bridge.Write}
    (wr:WritesReal T s A L ws) (g:ReadyAt T s A L B L.units.length f ws):
    ∃ v∈f++readInbox ws L.units.length,E T s A L B L.units.length (asEntry v):=by
  rcases g with ⟨v,vm,vr⟩|⟨w,wm,lt,wr'⟩
  · exact ⟨v,List.mem_append.mpr (.inl vm),vr⟩
  · have hi: w.dst=L.units.length:=by have h:=(wr w wm).1;omega
    have hm:decodeWrite w∈readInbox ws L.units.length:=(inbox_members _ _ _).mpr ⟨w,wm,hi,rfl⟩
    exact ⟨decodeWrite w,List.mem_append.mpr (.inr hm),by rwa [decode_entry,←hi]⟩
#print axioms read_real
#print axioms ready_advance
#print axioms causal_verify
#print axioms causal_sound
#print axioms ready_final
end AFStageCausal
