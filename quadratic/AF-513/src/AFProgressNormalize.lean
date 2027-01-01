import AFProgress
namespace AFProgressNormalize
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical AFMain AFProgress AFMainLocal
abbrev Station:=P2775Temporal.AFBridge.Station

theorem anchor_same {P:Policy} {C:Cuts} {i:Nat} {u v:Entry}
    (h:Anchor P C (i,v)) (hk:key u.state=key v.state) (hb:u.state.b=v.state.b):
    Anchor P C (i,u):=by
  unfold Anchor at h ⊢
  change i=0∨i=C.count∨u.state.a+u.state.l≤P.threshold i∨u.state.b≤32∨
    P.blockFirst i (u.state.a+u.state.l)=true
  change i=0∨i=C.count∨v.state.a+v.state.l≤P.threshold i∨v.state.b≤32∨
    P.blockFirst i (v.state.a+v.state.l)=true at h
  unfold key at hk
  rwa [hk,hb]

-- The nine-slot replacement retains an anchor's debt and inventory exactly.
theorem directory_anchor_cover {T:RootedTree} {s B i:Nat} {A:Holes} {C:Cuts} {P:Policy}
    {xs:List Entry} {e:Entry} (hr:∀ e∈xs,Real T s A C (i,e)) (he:e∈xs)
    (h:Anchor P C (i,e)∧Good T s A C B (i,e))
    (hcut:(∃ r rs,C.post i=r::rs∧Station r)∨(∃ r,C.post i=[r]∧r.terminal=true)):
    ∃ u∈directory xs,Anchor P C (i,u)∧Good T s A C B (i,u):=by
  have hv:∀ e∈xs,Valid e.state:=fun e he=>real_entry_valid (hr e he).2
  obtain ⟨l,hl,hk,hbetter⟩:=compress_covered (List.mem_map.mpr ⟨e,he,rfl⟩ :
      asLabel e∈xs.map asLabel)
  let u:=asEntry l
  have hu:u∈directory xs:=List.mem_map.mpr ⟨l,hl,rfl⟩
  have huv:=hv u (directory_in hu)
  obtain ⟨_,n,run,hcost⟩:=h.2
  have hcost':e.cost+n+T.dep s≤B:=hcost
  obtain ⟨m,hm,g⟩:=greedy_complete run (hv e he) (by simp [Dom])
  have hbound:e.cost+m+T.dep s≤B:=by omega
  have result:∃ z,GreedyRun u.state (C.post i) z∧u.cost+z≤e.cost+m:=by
    rcases hcut with ⟨r,rs,eq,hs⟩|⟨r,eq,hs⟩
    · rw [eq] at g ⊢
      exact slot_station huv (hv e he) hk hbetter hs g
    · rw [eq] at g ⊢
      exact slot_terminal huv (hv e he) hk hbetter hs g
  obtain ⟨z,hz,hzcost⟩:=result
  have hkey:key u.state=key e.state:=hk.1
  have hdebt:u.state.b=e.state.b:=hk.2.1
  refine ⟨u,hu,anchor_same h.1 hkey hdebt,hr u (directory_in hu),z,greedy_sound hz,?_⟩
  change u.cost+z+T.dep s≤B
  omega

-- Precise high-inventory zero-lock obligation, to be discharged by
-- AFUnit.high_unit_entry_locked plus source window geometry.
def ZeroSmall (T:RootedTree) (s:Nat) (A:Holes) (C:Cuts) (P:Policy) (i B:Nat):Prop :=
  ∀ e,Good T s A C B (i,e)→e.state.l=0→e.state.a+e.state.l≤P.threshold i

theorem trim_anchor_cover {T:RootedTree} {s B i:Nat} {A:Holes} {C:Cuts} {P:Policy}
    {xs:List Entry} {e:Entry} (hr:∀ e∈xs,Real T s A C (i,e)) (he:e∈xs)
    (h:Anchor P C (i,e)∧Good T s A C B (i,e)) (small:ZeroSmall T s A C P i B):
    ∃ u∈trim xs,Anchor P C (i,u)∧Good T s A C B (i,u):=by
  have spec:=trim_spec xs
  rcases spec.2.1 e he with he'|hdrop
  · exact ⟨e,he',h⟩
  · obtain ⟨u,hbest,hfee,hb⟩:=hdrop
    have hu:=real_entry_valid (hr u hbest.1).2
    have hv:=real_entry_valid (hr e he).2
    have dom:Dom u.state e.state:=⟨hb,by rw [hbest.2.1];exact hv.2.1,hbest.2.2.1⟩
    obtain ⟨_,c,hc,fee⟩:=h.2
    change e.cost+c+T.dep s≤B at fee
    obtain ⟨d,hd,g⟩:=greedy_complete hc hu dom
    have good:Good T s A C B (i,u):=by
      refine ⟨hr u hbest.1,d,greedy_sound g,?_⟩
      change u.cost+d+T.dep s≤B
      omega
    exact ⟨u,spec.2.2 _ _ hbest,.inr (.inr (.inl (small u good hbest.2.1))),good⟩

#print axioms anchor_same
#print axioms directory_anchor_cover
#print axioms trim_anchor_cover

theorem stationTotal_congr {qs ps:List Raw} (h:qs.map Raw.r=ps.map Raw.r):
    AFSelection.Actual.stationTotal qs=AFSelection.Actual.stationTotal ps:=by
  induction qs generalizing ps with
  | nil=>cases ps <;> simp_all [AFSelection.Actual.stationTotal]
  | cons q qs ih=>
    cases ps with
    | nil=>simp at h
    | cons p ps=>
      have hh:=List.cons.inj h
      simp [AFSelection.Actual.stationTotal,hh.1,ih hh.2]

-- Actual normalize (directory then trim) preserves the refined
-- restart-or-short proof witness at every noninitial station.
theorem normalize_ready_cover {T:RootedTree} {s B i:Nat} {A:Holes} {C:Cuts} {P:Policy}
    {xs:List Entry} (hr:∀ e∈xs,Real T s A C (i,e))
    (hcut:i=0∨∃ r rs,C.post i=r::rs∧Station r)
    (small:ZeroSmall T s A C P i B)
    (g:∃ e∈xs,Ready T s A C P B (i,e)):
    ∃ u∈normalize i xs,Ready T s A C P B (i,u):=by
  by_cases hi:i=0
  · simpa [normalize,hi] using g
  obtain ⟨r,rs,eq,hs⟩:=hcut.resolve_left hi
  obtain ⟨e,he,ready⟩:=g
  have hreal:∀ u∈directory xs,Real T s A C (i,u):=fun u hu=>hr u (directory_in hu)
  have anchorCase (h:Anchor P C (i,e)∧Good T s A C B (i,e)):
      ∃ u∈normalize i xs,Ready T s A C P B (i,u):=by
    obtain ⟨u,hu,good⟩:=directory_anchor_cover hr he h (.inl ⟨r,rs,eq,hs⟩)
    obtain ⟨v,hv,good'⟩:=trim_anchor_cover hreal hu good small
    exact ⟨v,by simpa [normalize,hi] using hv,.inl good'⟩
  rcases ready with anchor|short
  · exact anchorCase anchor
  · obtain ⟨re,qs,w,c,tail,n,tr,hz,heq,hsix,hw,run,hcost⟩:=short
    cases qs with
    | nil=>
      cases tr
      change e.state.b=0 at hz
      have anchor:Anchor P C (i,e):=.inr (.inr (.inr (.inl (by change e.state.b≤32;omega))))
      apply anchorCase
      exact ⟨anchor,short_good ⟨re,[],e.state,0,tail,n,.nil _,hz,heq,hsix,hw,run,hcost⟩⟩
    | cons q qs=>
      have heq':(q::qs).map Raw.r++tail=r::rs:=heq.symm.trans eq
      have hq:q.r=r:=by exact (List.cons.inj heq').1
      have hstation:Station q.r:=by rwa [hq]
      have hvalid:∀ v∈xs,Valid v.state:=fun v hv=>real_entry_valid (hr v hv).2
      have budget:AFVirtualShort.ShortBudget xs (q.r::qs.map Raw.r) tail ((B:Int)-T.dep s):=
        ⟨e,he,q::qs,w,c,n,rfl,tr,hz,run,by change e.cost+c+n+T.dep s≤B at hcost;omega⟩
      obtain ⟨u,hu,ps,z,m,d,hps,htr,hzero,hpost,hbound⟩:=AFVirtualShort.normalize_short_cover hvalid hstation budget
      have hom:ps.map Raw.r=(q::qs).map Raw.r:=hps
      have hmem:u∈normalize i xs:=by simpa [normalize,hi] using hu
      refine ⟨u,hmem,.inr ⟨normalize_real hr u hmem,ps,z,m,tail,d,htr,hzero,by rwa [hom],?_,?_,hpost,?_⟩⟩
      · rwa [stationTotal_congr hom]
      · rw [hom];exact hw
      · change u.cost+m+d+T.dep s≤B
        omega

#print axioms stationTotal_congr
#print axioms normalize_ready_cover
end AFProgressNormalize
