import TeachingOnlyUnlock
namespace TeachingGlobal
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local TeachingMetric TeachingRoute TeachingOnlyUnlock

theorem pull_front {α:Type} {xs:List α} {x:α} (m:x∈xs):
    ∃ rest,xs.Perm (x::rest):=by
  induction xs with
  | nil=>simp at m
  | cons a xs ih=>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨xs,.refl _⟩
    · obtain ⟨rest,h⟩:=ih m
      exact ⟨a::rest,(List.Perm.cons a h).trans (.swap _ _ _)⟩

theorem routePrice_perm {T:RootedTree} {y:Nat} {P:List ParkEntry} {L M:List Wire}
    (p:L.Perm M):routePrice T y P L=routePrice T y P M:=by
  unfold routePrice;rw [travel_perm T p]

def AtMostOneLocked (T:RootedTree) (y r:Nat) (pre:List ParkEntry) (L:List Wire):Prop:=
  ∀ e∈L,∀ f∈L,LockedAt T y r pre e→LockedAt T y r pre f→e=f

theorem unique_to_rest {T:RootedTree} {y r:Nat} {pre:List ParkEntry} {L M:List Wire}
    (h:AtMostOneLocked T y r pre L) (p:L.Perm M):AtMostOneLocked T y r pre M:=
  fun e em f fm a b=>h e (p.mem_iff.mpr em) f (p.mem_iff.mpr fm) a b

theorem no_locked_in_rest {T:RootedTree} {y r:Nat} {pre:List ParkEntry}
    {L prf rest:List Wire} {old:Wire}
    (h:AtMostOneLocked T y r pre L) (p:L.Perm (prf++rest))
    (hND:((prf++rest).map Prod.fst).Nodup)
    (om:old∈prf) (ol:LockedAt T y r pre old):
    ∀ e∈rest,¬LockedAt T y r pre e:=by
  rw [List.map_append] at hND
  have dis:∀ x∈prf.map Prod.fst,∀ y∈rest.map Prod.fst,x≠y:=(nodup_append_iff.mp hND).2.2
  intro e m g
  have eq:=h old (p.mem_iff.mpr (List.mem_append_left _ om)) e (p.mem_iff.mpr (List.mem_append_right _ m)) ol g
  subst e
  exact dis old.1 (List.mem_map.mpr ⟨old,om,rfl⟩) old.1 (List.mem_map.mpr ⟨old,m,rfl⟩) rfl

theorem no_source_in_rest {prf rest:List Wire} {a:Supply}
    (hND:((prf++rest).map Prod.fst).Nodup) (am:a∈prf.map Prod.fst):
    ∀ e∈rest,e.1≠a:=by
  rw [List.map_append] at hND
  have dis:∀ x∈prf.map Prod.fst,∀ y∈rest.map Prod.fst,x≠y:=(nodup_append_iff.mp hND).2.2
  intro e em eq
  exact dis a am e.1 (List.mem_map.mpr ⟨e,em,rfl⟩) eq.symm

-- Actual physical tagged matching on the rooted ascent. No arbitrary
-- fixed-prf exchange assumption: the complete wire list is transformed.
theorem low_lock_delete {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (h:Routing T y (inserted pre post r z) A L)
    (low:AtMostOneLocked T y r pre L):
    ∃ M, Routing T y (removed pre post) A M ∧
      routePrice T y (removed pre post) M+2≤routePrice T y (inserted pre post r z) L:=by
  classical
  have zm: z∈L.map Prod.snd:=(h.cover z).mpr ((tasks_delete (pre:=pre) (post:=post) (r:=r) (z:=z)).mpr (.inl rfl))
  obtain ⟨⟨a,v⟩,em,eq⟩:=List.mem_map.mp zm
  change v=z at eq
  subst v
  obtain ⟨rem,pr⟩:=pull_front em
  have hp:=h.perm pr
  by_cases release:∃ e∈rem,e.1=(true,z)
  · obtain ⟨⟨b,u⟩,bm,be⟩:=release
    change b=(true,z) at be
    subst b
    obtain ⟨rest,rr⟩:=pull_front bm
    have p2:L.Perm ((a,z)::((true,z),u)::rest):=pr.trans (.cons _ rr)
    have h2:=h.perm p2
    by_cases hasLock:∃ e∈rest,LockedAt T y r pre e
    · obtain ⟨⟨⟨tag,x⟩,w⟩,lm,locked⟩:=hasLock
      have te:tag=true:=locked.1
      subst tag
      obtain ⟨tail,lr⟩:=pull_front lm
      have p3:L.Perm ([(a,z),((true,x),w),((true,z),u)]++tail):=
        p2.trans ((List.Perm.cons _ (List.Perm.cons _ lr)).trans (List.Perm.cons _ (.swap _ _ _)))
      have hr:=h.perm p3
      have noS:=no_source_in_rest (prf:=[(a,z),((true,x),w),((true,z),u)])
        hr.sources (a:=(true,z)) (by simp)
      have noL:=no_locked_in_rest low p3 hr.sources (old:=((true,x),w)) (by simp) locked
      have saf:RestSafe T y r z pre tail := fun e em=>⟨noS e em,noL e em⟩
      have res:=delete11 vy parks a tail hr locked saf
      exact ⟨_,res.1,by rw [routePrice_perm p3];exact res.2⟩
    · have noS:=no_source_in_rest (prf:=[(a,z),((true,z),u)]) h2.sources (a:=(true,z)) (by simp)
      have saf:RestSafe T y r z pre rest :=fun e em=>⟨noS e em,fun l=>hasLock ⟨e,em,l⟩⟩
      have res:=delete01 vy parks a rest h2 saf
      exact ⟨_,res.1,by rw [routePrice_perm p2];exact res.2⟩
  · by_cases hasLock:∃ e∈rem,LockedAt T y r pre e
    · obtain ⟨⟨⟨tag,x⟩,w⟩,lm,locked⟩:=hasLock
      have te:tag=true:=locked.1
      subst tag
      obtain ⟨tail,rr⟩:=pull_front lm
      have p2:L.Perm ([(a,z),((true,x),w)]++tail):=pr.trans (.cons _ rr)
      have h2:=h.perm p2
      have saf:RestSafe T y r z pre tail:=by
        intro e em
        refine ⟨fun es=>release ⟨e,rr.mem_iff.mpr (.tail _ em),es⟩,?_⟩
        exact no_locked_in_rest low p2 h2.sources (old:=((true,x),w)) (by simp) locked e em
      have res:=delete10 vy parks a tail h2 locked saf
      exact ⟨_,res.1,by rw [routePrice_perm p2];exact res.2⟩
    · have saf:RestSafe T y r z pre rem:=fun e em=>⟨fun es=>release ⟨e,em,es⟩,fun l=>hasLock ⟨e,em,l⟩⟩
      have res:=delete00 vy parks a rem hp saf
      exact ⟨_,res.1,by rw [routePrice_perm pr];exact res.2⟩

-- Any optimum among actual rooted-ascent routings cannot have at most
-- one selected still-locked old source at an ordinary strict-interior park.
theorem ordinary_optimum_requires_two {T:RootedTree} {y r z:Nat} {pre post:List ParkEntry} {A:Holes} {L:List Wire}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 (inserted pre post r z))
    (h:Routing T y (inserted pre post r z) A L)
    (opt:∀ P M,ValidParks T.cutTree (ascent T y) (T.dep y) 0 P→Routing T y P A M→
      routePrice T y (inserted pre post r z) L≤routePrice T y P M):
    ∃ e∈L,∃ f∈L,e≠f∧LockedAt T y r pre e∧LockedAt T y r pre f:=by
  classical
  apply Classical.byContradiction
  intro hnot
  have low:AtMostOneLocked T y r pre L:=by
    intro e em f fm eL fL
    by_cases eq:e=f
    · exact eq
    · exact False.elim (hnot ⟨e,em,f,fm,eq,eL,fL⟩)
  obtain ⟨M,m,le⟩:=low_lock_delete vy parks h low
  have d:=opt _ _ (deleted_parks parks) m
  omega

#print axioms pull_front
#print axioms routePrice_perm
#print axioms no_locked_in_rest
#print axioms no_source_in_rest
#print axioms low_lock_delete
#print axioms ordinary_optimum_requires_two
end TeachingGlobal
