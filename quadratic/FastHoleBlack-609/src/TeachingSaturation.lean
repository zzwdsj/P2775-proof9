import TeachingGlobal
namespace TeachingSaturation
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local TeachingMetric TeachingRoute TeachingOnlyUnlock TeachingGlobal

theorem center_level {T:RootedTree} {y i:Nat} (vy:T.valid y) (hi:i≤T.dep y):
    level T y (ascent T y i)=i:=by
  simpa [level,ascent] using spine_project (ascent_spine vy) hi

theorem center_task {T:RootedTree} {y i:Nat} {P:List ParkEntry} (ip:0<i) (hi:i≤T.dep y):
    Tasks T y P (ascent T y i):=by
  unfold Tasks taskVertices
  exact List.mem_append_left _ (mainRange_mem.mpr ⟨i,ip,by omega,rfl⟩)

theorem side_newer_cost {T:RootedTree} {y a b i x w:Nat} (vy:T.valid y)
    (park:Parking T.cutTree (ascent T y) (T.dep y) a x)
    (ai:a≤i) (ib:i<b) (bn:b≤T.dep y) (future:b≤level T y w):
    T.cutTree.distance (ascent T y i) w+1≤T.cutTree.distance x w:=by
  have h:=side_release_root vy park (by omega : a<level T y w)
  by_cases same:a=i
  · subst i; omega
  · have m:=across_center_root vy (by omega : 0<i) (by omega : i≤T.dep y) 
      (x:=ascent T y a) (w:=w) (by
        rw [center_level vy (by omega : a≤T.dep y)];omega) (by omega)
    omega

theorem replace_source_prefix {T:RootedTree} {y:Nat} {P:List ParkEntry} {A:Holes}
    {a b:Supply} {w:Nat} {rest:List Wire}
    (route:Routing T y P A ((a,w)::rest))
    (fresh:b∉rest.map Prod.fst)
    (can:CanSend T y P A b w):
    Routing T y P A ((b,w)::rest):=by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [List.map_cons,List.nodup_cons] at route ⊢
    exact ⟨fresh,(List.nodup_cons.mp route.sources).2⟩
  · exact route.unique
  · exact route.cover
  · intro e em
    rcases List.mem_cons.mp em with eq|mem
    · subst e;exact can
    · exact route.send e (List.mem_cons_of_mem _ mem)

theorem replace_old_wire {T:RootedTree} {y:Nat} {P:List ParkEntry} {A:Holes}
    {a b:Supply} {w:Nat} {L:List Wire}
    (route:Routing T y P A L) (em:(a,w)∈L) (fresh:b∉L.map Prod.fst)
    (can:CanSend T y P A b w) (gain:T.cutTree.distance b.2 w+1≤T.cutTree.distance a.2 w):
    ∃ M,Routing T y P A M ∧ routePrice T y P M+1≤routePrice T y P L:=by
  obtain ⟨rest,p⟩:=TeachingGlobal.pull_front em
  have rt:=route.perm p
  have fresh':b∉rest.map Prod.fst:=by
    intro m;apply fresh
    exact (p.map Prod.fst).mem_iff.mpr (by simp [m])
  refine ⟨(b,w)::rest,replace_source_prefix rt fresh' can,?_⟩
  rw [routePrice_perm p]
  simp only [routePrice,travel,List.map_cons,List.sum_cons,spanFee]
  omega

-- A complete old selected release not yet unlocked until after the
-- corridor can be replaced by any physically unselected visited centre.
-- Covers normal older layers and a fresh side-root release at the left station.
theorem corridor_replaces {T:RootedTree} {y a b i x w:Nat} {P:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (h:Routing T y P A L)
    (xp:((true,x),w)∈L) (unused:(true,ascent T y i)∉L.map Prod.fst)
    (apos:0<a) (ai:a≤i) (ib:i<b) (bn:b≤T.dep y)
    (old:level T y x<a∨Parking T.cutTree (ascent T y) (T.dep y) a x)
    (locked:∀ q∈layers P,level T y x<q→b≤q):
    ∃ M,Routing T y P A M ∧ routePrice T y P M+1≤routePrice T y P L:=by
  obtain ⟨_,q,qm,xq,qw⟩:=h.send ((true,x),w) xp
  change level T y x<q at xq
  change q<level T y w at qw
  have bq:=locked q qm xq
  have future:b≤level T y w:=by omega
  have can:CanSend T y P A (true,ascent T y i) w:=by
    refine ⟨.inr (center_task (by omega) (by omega)),q,qm,?_,qw⟩
    rw [center_level vy (by omega)];omega
  apply replace_old_wire h xp unused can
  rcases old with old|park
  · exact newer_strict_cost vy apos ai ib bn old future
  · exact side_newer_cost vy park ai ib bn future

-- Strict global optimality implies saturation of every actual centre
-- in an ordinary nonempty corridor with a still-locked earlier wire.
theorem optimum_corridor_full {T:RootedTree} {y a b x w:Nat} {P:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (h:Routing T y P A L)
    (opt:∀ M,Routing T y P A M→routePrice T y P L≤routePrice T y P M)
    (xp:((true,x),w)∈L)
    (apos:0<a) (bn:b≤T.dep y)
    (old:level T y x<a∨Parking T.cutTree (ascent T y) (T.dep y) a x)
    (locked:∀ q∈layers P,level T y x<q→b≤q):
    ∀ i,a≤i→i<b→(true,ascent T y i)∈L.map Prod.fst:=by
  classical
  intro i ai ib
  by_cases used:(true,ascent T y i)∈L.map Prod.fst
  · exact used
  · exfalso
    obtain ⟨M,hm,g⟩:=corridor_replaces vy h xp used apos ai ib bn old locked
    have u:=opt M hm
    omega

#print axioms center_level
#print axioms center_task
#print axioms side_newer_cost
#print axioms replace_source_prefix
#print axioms replace_old_wire
#print axioms corridor_replaces
#print axioms optimum_corridor_full
end TeachingSaturation
