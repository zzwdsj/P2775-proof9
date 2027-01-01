import TeachingSaturationActual
namespace TeachingPhysical
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local TeachingMetric TeachingRoute TeachingOnlyUnlock TeachingGlobal TeachingSaturation TeachingSaturationActual

-- Translate a true tagged matching to an actual sequence of robot and
-- obstacle moves at its stated budget, using old verified equivalence.
theorem routing_achieves {T:RootedTree} {y:Nat} {P:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (ny:y≠T.root) (valid:ValidHoles T.cutTree A) (free:A y=true)
    (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (h:Routing T y P A L):
    SolvesWithin T ⟨y,A⟩ (routePrice T y P L):=by
  have dp:=T.depth_step y vy ny
  have ex:ExactRoute T.cutTree (ascent T y) (T.dep y) P A (travel T L):=
    exact_tagged.mpr ⟨L,h,Nat.le_refl _⟩
  obtain ⟨b,k,run,le⟩:=(rooted_route_iff (ascent_spine vy) (by omega) parks valid free (travel T L)).mpr ex
  refine ⟨⟨ascent T y (T.dep y),b⟩,k,(routeWords (ascent T y) (T.dep y) P).flatten,ascent_root vy,?_,?_⟩
  · simpa [ascent] using run
  · have len:=up_length (Nat.zero_le _) parks
    change (routeWords (ascent T y) (T.dep y) P).flatten.length=_ at len
    unfold routePrice
    rw [len]
    omega

theorem low_lock_physical_savings {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (ny:y≠T.root) (valid:ValidHoles T.cutTree A) (free:A y=true)
    (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (h:Routing T y (inserted pre post r z) A L)
    (low:AtMostOneLocked T y r pre L):
    ∃ B,SolvesWithin T ⟨y,A⟩ B ∧ B+2≤routePrice T y (inserted pre post r z) L:=by
  obtain ⟨M,hm,le⟩:=low_lock_delete vy parks h low
  exact ⟨_,routing_achieves vy ny valid free (deleted_parks parks) hm,le⟩

-- For a physical optimum represented by a complete ordinary routing,
-- low unlock count is impossible even when all possible robot traces
-- (including alternative initial turning routes) are competing.
theorem physical_optimum_two_locks {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (ny:y≠T.root) (valid:ValidHoles T.cutTree A) (free:A y=true)
    (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (h:Routing T y (inserted pre post r z) A L)
    (optimal:∀ B,SolvesWithin T ⟨y,A⟩ B→routePrice T y (inserted pre post r z) L≤B):
    ¬AtMostOneLocked T y r pre L:=by
  intro low
  obtain ⟨B,sol,le⟩:=low_lock_physical_savings vy ny valid free parks h low
  have o:=optimal B sol
  omega

theorem physical_optimum_full {T:RootedTree} {y a b x w:Nat} {P:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (ny:y≠T.root) (valid:ValidHoles T.cutTree A) (free:A y=true)
    (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (h:Routing T y P A L)
    (optimal:∀ B,SolvesWithin T ⟨y,A⟩ B→routePrice T y P L≤B)
    (xp:((true,x),w)∈L) (apos:0<a) (bn:b≤T.dep y) (earlier:level T y x≤a)
    (locked:∀ q∈layers P,level T y x<q→b≤q):
    ∀ i,a≤i→i<b→(true,ascent T y i)∈L.map Prod.fst:=
  physical_saturation vy parks h
    (fun _ hm=>optimal _ (routing_achieves vy ny valid free parks hm)) xp apos bn earlier locked

#print axioms routing_achieves
#print axioms low_lock_physical_savings
#print axioms physical_optimum_two_locks
#print axioms physical_optimum_full
end TeachingPhysical
