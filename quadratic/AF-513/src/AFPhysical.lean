import CenterSwap
import AFSelection
namespace AFPhysical
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local P2775Temporal

theorem canSend_mono {T:RootedTree} {y:Nat} {P:List ParkEntry} {A B:Holes} {b:Supply} {v:Nat}
    (hAB:∀ x,A x=true→B x=true) (h:CanSend T y P A b v):CanSend T y P B b v := by
  rcases b with ⟨k,z⟩
  cases k
  · simp only [CanSend,Bool.false_eq_true,if_false] at h ⊢
    exact ⟨hAB _ h.1,h.2⟩
  · simp only [CanSend,if_true] at h ⊢
    obtain ⟨h1,h2⟩:=h
    refine ⟨?_,h2⟩
    rcases h1 with ht|ht
    · exact Or.inl ⟨hAB _ ht.1,ht.2⟩
    · exact Or.inr ht

theorem routing_mono {T:RootedTree} {y:Nat} {P:List ParkEntry} {A B:Holes} {L:List Wire}
    (hAB:∀ x,A x=true→B x=true) (g:Routing T y P A L):Routing T y P B L :=
  ⟨g.sources,g.unique,g.cover,fun e he=>canSend_mono hAB (g.send e he)⟩

theorem canSend_source_valid {T:RootedTree} {y:Nat} {P:List ParkEntry} {A:Holes} {b:Supply} {v:Nat}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (va:ValidHoles T.cutTree A) (h:CanSend T y P A b v) : T.valid b.2 := by
  unfold CanSend at h
  split at h
  · rcases h.1 with h1|h2
    · exact va _ h1.1
    · exact task_vertex_valid (ascent_spine vy) parks h2
  · exact va _ h.1

theorem routing_absent_false_source {T:RootedTree} {y:Nat} {P:List ParkEntry} {A:Holes} {L:List Wire} {x:Nat}
    (g:Routing T y P A L) (ha:A x=false):
    (false,x)∉L.map Prod.fst := by
  intro h
  obtain ⟨⟨b,v⟩,hm,hb⟩:=List.mem_map.mp h
  change b=(false,x) at hb
  subst b
  have ht:=g.send _ hm
  simp [CanSend,ha] at ht

theorem routing_unused_center_strict {T:RootedTree} {y:Nat} {P:List ParkEntry} {A:Holes}
    {L:List Wire} {x:Nat} (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (va:ValidHoles T.cutTree A) (g:Routing T y P A L) (free:A x=true)
    (pos:0<level T y x) (task:Tasks T y P x) (unused:(false,x)∉L.map Prod.fst) :
    ∃ M,Routing T y P A M ∧ travel T M<travel T L ∧ Own x∈M := by
  obtain ⟨b,inc⟩:=g.pick task
  have hs:=g.send _ inc
  have hbv:=canSend_source_valid vy parks va hs
  have hxv:=va _ free
  have hne:b.2≠x:=by
    intro he
    rcases b with ⟨rel,b⟩
    change b=x at he
    subst b
    cases rel
    · exact unused (List.mem_map.mpr ⟨_,inc,rfl⟩)
    · simp [CanSend] at hs
      obtain ⟨_,r,_,h1,h2⟩:=hs
      omega
  have hd:=dist_pos hbv hxv hne
  obtain ⟨R,hp⟩:=pull_front inc
  have a:=g.perm hp
  have own:CanSend T y P A (false,x) x:=⟨free,pos⟩
  have nr:(R.map Prod.fst).Nodup:=(List.nodup_cons.mp a.sources).2
  have notR:(false,x)∉R.map Prod.fst:=fun hm=>unused
    ((hp.map Prod.fst).mem_iff.mpr (List.mem_cons.mpr (.inr hm)))
  refine ⟨Own x::R,a.rewire (List.nodup_cons.mpr ⟨notR,nr⟩) (.refl _) ?_,?_,by simp⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact own
    · exact a.send e (.tail _ he)
  · rw [travel_perm T hp]
    change T.cutTree.distance x x+travel T R < T.cutTree.distance b.2 x+travel T R
    have hz:T.cutTree.distance x x=0:=dist_diag _ _
    rw [hz]
    change 0<T.cutTree.distance b.2 x at hd
    omega

-- A temporarily omitted centre from a modified physical initial-hole map
-- is restored without disrupting any other task or source. Strict saving
-- is measured on the same park schedule, and hence also total route fee.
theorem deleted_center_strict {T:RootedTree} {y:Nat} {P:List ParkEntry} {A B:Holes}
    {L:List Wire} {x:Nat}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (vb:ValidHoles T.cutTree B)
    (hAB:∀ z,A z=true→B z=true) (g:Routing T y P A L)
    (old:A x=false) (free:B x=true) (pos:0<level T y x) (task:Tasks T y P x) :
    ∃ M,Routing T y P B M ∧ travel T M<travel T L ∧ Own x∈M :=
  routing_unused_center_strict vy parks vb (routing_mono hAB g) free pos task (routing_absent_false_source g old)

theorem strict_optimal_center {T:RootedTree} {y:Nat} {P:List ParkEntry} {A:Holes}
    {L:List Wire} {x:Nat}
    (vy:T.valid y) (parks:ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)
    (va:ValidHoles T.cutTree A) (g:Routing T y P A L) (free:A x=true)
    (pos:0<level T y x) (task:Tasks T y P x)
    (opt:∀ M,Routing T y P A M→travel T L≤travel T M):
    (false,x)∈L.map Prod.fst := by
  by_cases h:(false,x)∈L.map Prod.fst
  · exact h
  · obtain ⟨M,hm,le,_⟩:=routing_unused_center_strict vy parks va g free pos task h
    have ho:=opt M hm
    omega


theorem front_mono {T:RootedTree} {s:Nat} {Q:List ParkEntry} {A B:Holes}
    {F:List Wire} {u k:List Nat} {i:List Supply}
    (hAB:∀ x,A x=true→B x=true) (g:FrontPlan T s Q A F u k i):
    FrontPlan T s Q B F u k i := by
  refine ⟨g.distinct,g.tasks,?_,?_,g.waitFor⟩
  · intro e he
    obtain ⟨p,q⟩:=g.pair e he
    exact ⟨p,canSend_mono hAB q⟩
  · intro b hb
    obtain ⟨q,h,p⟩:=g.borrow b hb
    exact ⟨q,hAB _ h,p⟩

theorem front_absent_false_source {T:RootedTree} {s:Nat} {Q:List ParkEntry} {A:Holes}
    {F:List Wire} {u k:List Nat} {i:List Supply} {x:Nat}
    (g:FrontPlan T s Q A F u k i) (ha:A x=false) :
    (false,x)∉i++F.map Prod.fst := by
  intro hm
  rcases List.mem_append.mp hm with h|h
  · have hg:=g.borrow _ h
    simp [Lender,ha] at hg
  · obtain ⟨⟨z,v⟩,hh,he⟩:=List.mem_map.mp h
    change z=(false,x) at he
    subst z
    have hsend:CanSend T s Q A (false,x) v:=(g.pair _ hh).2
    simp [CanSend,ha] at hsend

-- Restore the same probe donor when additional initial centres are made
-- white again. The donor was selected from A, so a newly restored centre
-- cannot be that donor; parent(s) itself was not changed.
theorem donate_restore {T:RootedTree} {s:Nat} {A B D:Holes} {need:Bool} {cost:Nat}
    (g:Donate T s A need D cost) (hAB:∀ x,A x=true→B x=true)
    (hpar:A (T.par s)=B (T.par s)) :
    ∃ E,Donate T s B need E cost ∧ (∀ x,D x=true→E x=true) ∧
      (∀ x,A x=false→B x=true→D x=false∧E x=true) := by
  cases g with
  | none=>exact ⟨B,.none,hAB,fun x h1 h2=>⟨h1,h2⟩⟩
  | @give v hp hv hl=>
    refine ⟨shift B (v,T.par s),.give (by rwa [←hpar]) (hAB _ hv) hl,?_,?_⟩
    · intro x h
      by_cases hx:x=v
      · simp [shift,hx] at h
      · by_cases hx':x=T.par s
        · subst x; simp [shift,hx]
        · simp [shift,hx,hx'] at h ⊢
          exact hAB _ h
    · intro x h1 h2
      have hx:x≠v:=fun he=>by rw [he,hv] at h1;contradiction
      have hx':x≠T.par s:=fun he=>by rw [he] at h1 h2; simp [h1,h2] at hpar
      simp [shift,hx,hx',h1,h2]

theorem donate_valid {T:RootedTree} {s:Nat} {A D:Holes} {need:Bool} {d:Nat}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A)
    (g:Donate T s A need D d) : ValidHoles T.cutTree D := by
  cases g with
  | none=>exact va
  | @give v h1 h2 h3 =>
    intro x hx
    by_cases hv:x=v
    · simp [shift,hv] at hx
    · by_cases hp:x=T.par s
      · subst x
        exact (ascent_spine vs).valid 1 (by have :=T.depth_step _ vs ns;omega)
      · simp [shift,hv,hp] at hx
        exact va _ hx

-- This is the actual arithmetic-entry/FrontPlan old proof interface,
-- unlike the stand-alone Routing inequality: reducing an unused center
-- strictly improves the *whole* entry+front fee after refunding freed
-- rear inventory. Original entry offer is supplied with board B.
theorem front_restored_strict_budget {T:RootedTree} {s:Nat} {A B D:Holes}
    {t:EntryState} {p d:Nat} {Q:List ParkEntry} {F:List Wire}
    {u k:List Nat} {i:List Supply} {x:Nat}
    (vs:T.valid s) (ns:s≠T.root) (vb:ValidHoles T.cutTree B)
    (hAB:∀ z,A z=true→B z=true) (hpar:A (T.par s)=B (T.par s))
    (off:ArithmeticOffer T s B t p) (don:Donate T s A t.need D d)
    (good:Good T s Q) (neg:t.b≤0)
    (plan:FrontPlan T s Q D F u k i)
    (ha:u.length=t.a) (hl:k.length=t.l) (hi:i.length=t.b.natAbs)
    (old:A x=false) (free:B x=true) (pos:0<level T s x) (task:Tasks T s Q x) :
    ∃ n,ArithmeticBudget T ⟨s,B⟩ n ∧
      n<p+d+2*Q.length+frontPrice T s F u k i+T.dep s := by
  obtain ⟨E,don',mono,restored⟩:=donate_restore don hAB hpar
  obtain ⟨hxD,hxE⟩:=restored x old free
  have ve:=donate_valid vs ns vb don'
  have plan':=front_mono mono plan
  have unused:=front_absent_false_source plan hxD
  obtain ⟨G,U,K,g,hu,hk,hfee⟩:=plan'.reduce_unused ve hxE pos task unused
  obtain ⟨p',off',href⟩:=off.refund (a:=U.length) (l:=K.length) (by omega) (by omega)
  refine ⟨p'+d+2*Q.length+frontPrice T s G U K i+T.dep s,?_,?_⟩
  · refine ⟨⟨U.length,K.length,t.b,t.need⟩,p',d+2*Q.length+frontPrice T s G U K i,off',?_,by simp [Nat.add_assoc]⟩
    exact ⟨E,d,Q,frontPrice T s G U K i,don',good,neg,⟨G,U,K,i,g,rfl,rfl,hi,rfl⟩,rfl⟩
  · unfold loadFee at hfee
    omega

end AFPhysical

#print axioms AFPhysical.canSend_mono
#print axioms AFPhysical.routing_mono
#print axioms AFPhysical.canSend_source_valid
#print axioms AFPhysical.routing_absent_false_source
#print axioms AFPhysical.routing_unused_center_strict
#print axioms AFPhysical.deleted_center_strict
#print axioms AFPhysical.strict_optimal_center
#print axioms AFPhysical.front_mono
#print axioms AFPhysical.front_absent_false_source
#print axioms AFPhysical.donate_restore
#print axioms AFPhysical.donate_valid
#print axioms AFPhysical.front_restored_strict_budget

