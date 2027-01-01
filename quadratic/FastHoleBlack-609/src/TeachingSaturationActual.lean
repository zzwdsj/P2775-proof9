import TeachingSaturation
namespace TeachingSaturationActual
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local TeachingMetric TeachingRoute TeachingOnlyUnlock TeachingGlobal TeachingSaturation

theorem real_same_layer_source {T:RootedTree} {y a x w:Nat} {P:List ParkEntry} {A:Holes}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (apos:0<a) (la:level T y x=a)
    (send:CanSend T y P A (true,x) w):
    x=ascent T y a∨Parking T.cutTree (ascent T y) (T.dep y) a x:=by
  have src:((A x=true∧¬0<level T y x)∨Tasks T y P x):=send.1
  have task:Tasks T y P x:=src.resolve_left (by intro h;exact h.2 (by omega))
  unfold Tasks taskVertices at task
  rcases List.mem_append.mp task with m|m
  · obtain ⟨i,ip,hin,eq⟩:=mainRange_mem.mp m
    have lev:=center_level vy (by omega : i≤T.dep y)
    rw [eq,lev] at la
    exact .inl (by rw [eq,la])
  · obtain ⟨⟨r,z⟩,m,e⟩:=List.mem_map.mp m
    change z=x at e
    subst z
    have park:Parking T.cutTree (ascent T y) (T.dep y) r x:=(parks.1 (r,x) m).2
    have pp:level T y x=r:=by
      simpa [level,ascent] using parking_projection (ascent_spine vy) park
    have eq:r=a:=pp.symm.trans la
    exact .inr (eq ▸ park)

theorem same_center_cost {T:RootedTree} {y a b i w:Nat} (vy:T.valid y)
    (ai:a<i) (ib:i<b) (bn:b≤T.dep y) (future:b≤level T y w):
    T.cutTree.distance (ascent T y i) w+1≤T.cutTree.distance (ascent T y a) w:=by
  have h:=across_center_root vy (by omega : 0<i) (by omega : i≤T.dep y)
    (x:=ascent T y a) (w:=w) (by rw [center_level vy (by omega : a≤T.dep y)]; omega) (by omega)
  omega

-- All earlier and same-layer releases are recovered directly from
-- a true CanSend and legal tree, not a case guessed by the DP.
theorem physical_saturation {T:RootedTree} {y a b x w:Nat} {P:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (h:Routing T y P A L)
    (opt:∀ M,Routing T y P A M→routePrice T y P L≤routePrice T y P M)
    (xp:((true,x),w)∈L)
    (apos:0<a) (bn:b≤T.dep y) (earlier:level T y x≤a)
    (locked:∀ q∈layers P,level T y x<q→b≤q):
    ∀ i,a≤i→i<b→(true,ascent T y i)∈L.map Prod.fst:=by
  classical
  intro i ai ib
  by_cases old:level T y x<a
  · exact optimum_corridor_full vy h opt xp apos bn (.inl old) locked i ai ib
  · have la:level T y x=a:=by omega
    have send:=h.send ((true,x),w) xp
    rcases real_same_layer_source vy parks apos la send with center|park
    · subst x
      by_cases eq:a=i
      · subst i; exact List.mem_map.mpr ⟨_,xp,rfl⟩
      · by_cases used:(true,ascent T y i)∈L.map Prod.fst
        · exact used
        · exfalso
          obtain ⟨_,q,qm,xq,qw⟩:=send
          change level T y (ascent T y a)<q at xq
          change q<level T y w at qw
          have bq:=locked q qm xq
          have can:CanSend T y P A (true,ascent T y i) w:=by
            refine ⟨.inr (center_task (by omega) (by omega)),q,qm,?_,qw⟩
            rw [center_level vy (by omega)]; omega
          obtain ⟨M,hm,g⟩:=replace_old_wire h xp used can (same_center_cost vy (by omega) ib bn (by omega))
          have u:=opt M hm
          omega
    · exact optimum_corridor_full vy h opt xp apos bn (.inr park) locked i ai ib

-- No prior unlock and no parking within the current corridor
-- imply exactly the locked-until-end hypothesis.
theorem lock_until_end {T:RootedTree} {y a b x:Nat} {P:List ParkEntry}
    (before:¬∃ q∈layers P,level T y x<q∧q<a)
    (corridor:∀ q∈layers P,a≤q→b≤q):
    ∀ q∈layers P,level T y x<q→b≤q:=by
  intro q qm xl
  by_cases aq:a≤q
  · exact corridor q qm aq
  · exact False.elim (before ⟨q,qm,xl,by omega⟩)

#print axioms real_same_layer_source
#print axioms same_center_cost
#print axioms physical_saturation
#print axioms lock_until_end
end TeachingSaturationActual
