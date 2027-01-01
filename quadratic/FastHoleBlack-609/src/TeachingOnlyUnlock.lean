import TeachingRoute
namespace TeachingOnlyUnlock
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local TeachingMetric TeachingRoute

def routePrice (T:RootedTree) (y:Nat) (P:List ParkEntry) (L:List Wire):Nat:=
  T.dep y+2*P.length+travel T L

def RestSafe (T:RootedTree) (y r z:Nat) (pre:List ParkEntry) (rest:List Wire):Prop:=
  ∀ e∈rest,e.1≠(true,z) ∧ ¬LockedAt T y r pre e

theorem rest_send {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes}
    {old rest:List Wire} (h:Routing T y (inserted pre post r z) A (old++rest))
    (safe:RestSafe T y r z pre rest):
    ∀ e∈rest,CanSend T y (removed pre post) A e.1 e.2:=by
  intro e m
  exact rest_wire_survives (safe e m).1 (h.send e (List.mem_append_right _ m)) (safe e m).2

theorem total_strict {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {L M:List Wire}
    (h:travel T M≤travel T L):
    routePrice T y (removed pre post) M+2≤routePrice T y (inserted pre post r z) L:=by
  unfold routePrice removed inserted
  simp only [List.length_append,List.length_cons]
  omega

-- No old indispensable source and no chosen new side-root release.
theorem delete00 {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (a:Supply) (rest:List Wire)
    (h:Routing T y (inserted pre post r z) A ([(a,z)]++rest))
    (safe:RestSafe T y r z pre rest):
    Routing T y (removed pre post) A rest ∧
    routePrice T y (removed pre post) rest+2≤routePrice T y (inserted pre post r z) ([(a,z)]++rest):=by
  have route:=replace_prefix (old:=[(a,z)]) (new:=[]) (rest:=rest) vy parks h (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (rest_send h safe)
  refine ⟨by simpa using route,total_strict ?_⟩
  simp [travel]

-- No old indispensable source; reroute the old payer to the future task
-- formerly paid by the parking root's own delayed release.
theorem delete01 {T:RootedTree} {y r z u:Nat} {pre post:List ParkEntry} {A:Holes}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (a:Supply) (rest:List Wire)
    (h:Routing T y (inserted pre post r z) A ([(a,z),((true,z),u)]++rest))
    (safe:RestSafe T y r z pre rest):
    Routing T y (removed pre post) A ([(a,u)]++rest) ∧
    routePrice T y (removed pre post) ([(a,u)]++rest)+2≤routePrice T y (inserted pre post r z) ([(a,z),((true,z),u)]++rest):=by
  have park:Parking T.cutTree (ascent T y) (T.dep y) r z:=(parks.1 (r,z) (by simp [inserted])).2
  have lz:level T y z=r:=by simpa [level,ascent] using parking_projection (ascent_spine vy) park
  have sendZ:=h.send (a,z) (by simp)
  obtain ⟨_,q,_,zq,qu⟩:=h.send ((true,z),u) (by simp)
  change level T y z<q at zq
  change q<level T y u at qu
  have later:r<level T y u:=by omega
  have ne:u≠z:=by intro e;subst u;omega
  have newSend:=payment_later lz later sendZ
  have route:=replace_prefix (old:=[(a,z),((true,z),u)]) (new:=[(a,u)]) (rest:=rest)
    vy parks h (by simp) (by simp) (by simp) (by simp)
    (by intro v;simp;omega) (by intro e m;rcases List.mem_singleton.mp m with rfl;exact newSend)
    (rest_send h safe)
  refine ⟨route,total_strict ?_⟩
  have c:=pay_later_cost (T:=T.cutTree) (a:=a.2) (z:=z) (u:=u)
  simp [travel,spanFee];omega

-- One old lock, no chosen new release; redirect the payer to the old
-- lock's future destination; deleting that source is permitted.
theorem delete10 {T:RootedTree} {y r z x w:Nat} {pre post:List ParkEntry} {A:Holes}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (a:Supply) (rest:List Wire)
    (h:Routing T y (inserted pre post r z) A ([(a,z),((true,x),w)]++rest))
    (oldLocked:LockedAt T y r pre ((true,x),w))
    (safe:RestSafe T y r z pre rest):
    Routing T y (removed pre post) A ([(a,w)]++rest) ∧
    routePrice T y (removed pre post) ([(a,w)]++rest)+2≤routePrice T y (inserted pre post r z) ([(a,z),((true,x),w)]++rest):=by
  have park:Parking T.cutTree (ascent T y) (T.dep y) r z:=(parks.1 (r,z) (by simp [inserted])).2
  have lz:level T y z=r:=by simpa [level,ascent] using parking_projection (ascent_spine vy) park
  have later:r<level T y w:=oldLocked.2.2.1
  have early:level T y x<r:=oldLocked.2.1
  have ne:w≠z:=by intro e;subst w;omega
  have newSend:=payment_later lz later (h.send (a,z) (by simp))
  have route:=replace_prefix (old:=[(a,z),((true,x),w)]) (new:=[(a,w)]) (rest:=rest)
    vy parks h (by simp) (by simp) (by simp) (by simp)
    (by intro v;simp;omega) (by intro e m;rcases List.mem_singleton.mp m with rfl;exact newSend)
    (rest_send h safe)
  refine ⟨route,total_strict ?_⟩
  have c:=one_old_cost vy park (a:=a.2) early later
  simp [travel,spanFee];omega

-- One old lock and new root release. Retain the old source but let the
-- *later* intervening park of the deleted side-root release unlock it.
theorem delete11 {T:RootedTree} {y r z x w u:Nat} {pre post:List ParkEntry} {A:Holes}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (a:Supply) (rest:List Wire)
    (h:Routing T y (inserted pre post r z) A ([(a,z),((true,x),w),((true,z),u)]++rest))
    (oldLocked:LockedAt T y r pre ((true,x),w))
    (safe:RestSafe T y r z pre rest):
    Routing T y (removed pre post) A ([(a,w),((true,x),u)]++rest) ∧
    routePrice T y (removed pre post) ([(a,w),((true,x),u)]++rest)+2≤routePrice T y (inserted pre post r z) ([(a,z),((true,x),w),((true,z),u)]++rest):=by
  have park:Parking T.cutTree (ascent T y) (T.dep y) r z:=(parks.1 (r,z) (by simp [inserted])).2
  have lz:level T y z=r:=by simpa [level,ascent] using parking_projection (ascent_spine vy) park
  have later:r<level T y w:=oldLocked.2.2.1
  have early:level T y x<r:=oldLocked.2.1
  have new0:=h.send ((true,z),u) (by simp)
  have new0':=new0
  obtain ⟨_,q,_,zq,qu⟩:=new0'
  change level T y z<q at zq
  change q<level T y u at qu
  have lateU:r<level T y u:=by omega
  have ne:w≠z:=by intro e;subst w;omega
  have ne2:u≠z:=by intro e;subst u;omega
  have newSend:=payment_later lz later (h.send (a,z) (by simp))
  have oldSend:=old_source_reuses_after lz early (h.send ((true,x),w) (by simp)) new0
  have srcs:=h.sources
  have dsts:=h.unique
  rw [List.map_append] at srcs dsts
  have sn:([a,(true,x),(true,z)]:List Supply).Nodup:=(nodup_append_iff.mp srcs).1
  have dn:([z,w,u]:List Nat).Nodup:=(nodup_append_iff.mp dsts).1
  have sn2:([a,(true,x)]:List Supply).Nodup:= (List.take_sublist 2 _).nodup sn
  have dn2:([w,u]:List Nat).Nodup:=(List.nodup_cons.mp dn).2
  have route:=replace_prefix (old:=[(a,z),((true,x),w),((true,z),u)])
    (new:=[(a,w),((true,x),u)]) (rest:=rest) vy parks h (by simp)
    sn2 (by intro v m;simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m ⊢;exact m.elim Or.inl (fun h=>.inr (.inl h))) dn2
    (by intro v;simp;omega)
    (by intro e m;rcases List.mem_cons.mp m with rfl|m;exact newSend;rcases List.mem_singleton.mp m with rfl;exact oldSend)
    (rest_send h safe)
  refine ⟨route,total_strict ?_⟩
  have c:=two_targets_cost vy park (a:=a.2) early later lateU
  simp [travel,spanFee];omega

#print axioms rest_send
#print axioms total_strict
#print axioms delete00
#print axioms delete01
#print axioms delete10
#print axioms delete11
end TeachingOnlyUnlock
