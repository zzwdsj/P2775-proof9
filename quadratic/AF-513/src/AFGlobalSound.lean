import AFOutputSpec
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFStageCausal

-- Soundness must not assume an optimum exists. In particular it needs to
-- reject a spurious finite answer for an unsolvable original board.
theorem causal_sound_only {T:RootedTree} {s:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    (allowed:List StageEvent) (i:Nat) (as:List SiteArgs) (f:List Label) (ws:List Bridge.Write)
    (len:i+as.length=L.units.length)
    (subset:∀ e∈causalEvents T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
        (fun t=>geometryFromSlice t (layoutSlice L t)) i as f ws,e∈allowed)
    (loc:∀ j<L.units.length,∀ (a:SiteArgs) (f:List Label) (ws:List Bridge.Write),
      let e:=exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) j a f (readInbox ws j)
      e∈allowed→LabelReal T s A L j f→WritesReal T s A L ws→
      LabelReal T s A L (j+1) e.out ∧
      WritesReal T s A L (computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
        (fun t=>geometryFromSlice t (layoutSlice L t))))
    (fr:LabelReal T s A L i f) (wr:WritesReal T s A L ws):
    let final:=causalFinalPair T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
          (fun t=>geometryFromSlice t (layoutSlice L t)) i as f ws
    LabelReal T s A L L.units.length final.1∧WritesReal T s A L final.2 := by
  induction as generalizing i f ws with
  | nil=>
    have h:i=L.units.length:=by simp at len;exact len
    subst i;exact ⟨fr,wr⟩
  | cons a as ih=>
    let e:=exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) i a f (readInbox ws i)
    let writes:=computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
          (fun t=>geometryFromSlice t (layoutSlice L t))
    have h:i<L.units.length:=by simp at len;omega
    have em:e∈allowed:=subset e (by simp [causalEvents,runCausalExact,e])
    have lc:=loc i h a f ws em fr wr
    have wreal:WritesReal T s A L (ws++writes):=by
      intro w wm
      rcases List.mem_append.mp wm with old|new
      · exact wr w old
      · exact lc.2 w new
    have sub:∀ e'∈causalEvents T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
        (fun t=>geometryFromSlice t (layoutSlice L t)) (i+1) as e.out (ws++writes),e'∈allowed:=by
      intro z zm
      exact subset z (by change z∈e::causalEvents _ _ _ _ _ _ _ _;exact List.mem_cons_of_mem _ zm)
    exact ih (i+1) e.out (ws++writes) (by simp at len;omega) sub lc.1 wreal

theorem actual_causal_sound_if_local {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (loc:∀ j<L.units.length,∀ (a:SiteArgs) (f:List Label) (ws:List Bridge.Write),
      let e:=exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L) j a f (readInbox ws j)
      e∈exactSourceEvents G s A L→LabelReal T s A L j f→WritesReal T s A L ws→
      LabelReal T s A L (j+1) e.out ∧
      WritesReal T s A L (computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
        (fun t=>geometryFromSlice t (layoutSlice L t)))) :
    LabelReal T s A L L.units.length (exactSourceFinalPair G s A L).1 ∧
    WritesReal T s A L (exactSourceFinalPair G s A L).2 := by
  have fr:LabelReal T s A L 0 (exactSourceInit G s A L):=by
    intro v vm
    simpa [AFZeroSmall.beforeAt,AFZeroSmall.layerRows] using initial_real G vs ns va ha nmax L eq v vm
  have wr:WritesReal T s A L []:=by simp [WritesReal]
  exact causal_sound_only (exactSourceEvents G s A L) 0 (trueSourceSites T.vertices.length L) (exactSourceInit G s A L) []
    (by simp [trueSourceSites,sourceSites]) (fun e m=>m) loc fr wr

#print axioms causal_sound_only
#print axioms actual_causal_sound_if_local
end P2775Temporal.AFBridge