import ForkGrammar
namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global P2775Grammar

structure RoundTrip (T : CutTree) (s v q : Nat) (rest : List Nat)
    (w t : World) (o : Nat) where
  a : Holes
  b : Holes
  preCost : Nat
  stationaryCost : Nat
  postCost : Nat
  sumCost : preCost+stationaryCost+postCost=o
  prefixPlan : Primitive T preCost [] w ⟨s,a⟩
  enterPlan : Primitive T 0 [v,q] ⟨s,a⟩ ⟨q,a⟩
  stationary : Primitive T stationaryCost [] ⟨q,a⟩ ⟨q,b⟩
  returnPlan : Primitive T 0 [v,s] ⟨q,b⟩ ⟨s,b⟩
  suffixPlan : Primitive T postCost rest ⟨s,b⟩ t
  entry : a s=true ∧ a v=true ∧ a q=true
  exit : b s=true ∧ b v=true ∧ b q=true
  entryValid : ValidHoles T a
  exitValid : ValidHoles T b

theorem extract_roundtrip {T : CutTree} {s v q o rest h t}
    (old : Primitive T o ([v,q,v,s]++rest) ⟨s,h⟩ t)
    (hs : T.valid s) (valid : ValidHoles T h) (free : h s=true) (hne : s≠q) :
    Nonempty (RoundTrip T s v q rest ⟨s,h⟩ t o) := by
  have old' : Primitive T o ([v,q]++([v,s]++rest)) ⟨s,h⟩ t := old
  rcases old'.split with ⟨w1,i,r,hSum,h1,hRest⟩
  rcases hRest.split with ⟨w2,j,k,hSum2,h2,h3⟩
  rcases two_step_normalized h1 hs hne free with ⟨p,u,a,hpu,hq,hpre,henter,hafter,hs0,hv0,hq0⟩
  have hqvalid := (primitive_valid_final h1 hs valid).1
  have hqfree := P2775BridgeTrace.end_free h1 free
  have w1eq : w1=⟨q,w1.holes⟩ := by cases w1; simp_all
  have h2' : Primitive T j [v,s] ⟨q,w1.holes⟩ w2 := by rwa [←w1eq]
  rcases two_step_normalized h2' (hq ▸ hqvalid) (Ne.symm hne) (hq ▸ hqfree) with
    ⟨m,l,b,hml,hEnd,hbefore,hreturn,hpost,hq1,hv1,hs1⟩
  rw [←w1eq] at hbefore
  have station : Primitive T (u+m) [] ⟨q,a⟩ ⟨q,b⟩ := hafter.append hbefore
  have suffix : Primitive T (l+k) rest ⟨s,b⟩ t := hpost.append h3
  have ha := (primitive_valid_final hpre hs valid).2
  have hb := (primitive_valid_final hbefore hqvalid (primitive_valid_final h1 hs valid).2).2
  exact ⟨⟨a,b,p,u+m,l+k,by omega,hpre,henter,station,hreturn,suffix,
    ⟨hs0,hv0,hq0⟩,⟨hs1,hv1,hq1⟩,ha,hb⟩⟩

-- Extract a real board witnessing a side-neighbour hole, or certify
-- every single intermediate stationary slide kept all side roots blocked.
theorem blocked_or_hole (ban : Nat→Prop) (a : Holes) :
    P2775Blocked.Blocked ban a ∨ ∃ z, ban z ∧ a z=true := by
  classical
  by_cases h : ∃ z, ban z ∧ a z=true
  · exact .inr h
  · exact .inl (by intro x hx; cases hax:a x; rfl; exact False.elim (h ⟨x,hx,hax⟩))

theorem stationary_or_witness_aux {T : CutTree} {o l s t}
    (h : Primitive T o l s t) (ban : Nat→Prop) :
    ∀ r a b, l=[] → s=⟨r,a⟩ → t=⟨r,b⟩ →
    P2775Blocked.StationarySlides T.distance T.edge r ban o a b ∨
      ∃ z mid i j, ban z ∧ mid z=true ∧ i+j=o ∧
        Primitive T i [] ⟨r,a⟩ ⟨r,mid⟩ ∧ Primitive T j [] ⟨r,mid⟩ ⟨r,b⟩ := by
  induction h with
  | nil w =>
    intro r a b hl hs ht
    have eq : a=b := by have hh:=hs.symm.trans ht; simpa using hh
    subst b
    rcases blocked_or_hole ban a with hb|⟨z,hz,hfree⟩
    · exact .inl (.nil hb)
    · exact .inr ⟨z,a,0,0,hz,hfree,rfl,.nil _,.nil _⟩
  | @exchange rr occ e o trace w hne h1 h2 hu hv he tail ih =>
    intro r a b hl hs ht
    subst trace
    cases hs
    rcases blocked_or_hole ban occ with hb|⟨z,hz,hfree⟩
    · rcases ih rr (shift occ e) b rfl rfl ht with stat|⟨z,mid,i,j,hz,hfree,hSum,hp,hq⟩
      · have hb' : P2775Blocked.Blocked ban (shift occ e) := by
          cases stat with
          | nil h => exact h
          | slide h0 h1 h2 h3 h4 h5 h6 h7 tail => exact h6
        exact .inl (.slide he hne h1 h2 hu hv hb hb' stat)
      · exact .inr ⟨z,mid,T.distance e.1 e.2+i,j,hz,hfree,by omega,
          .exchange hne h1 h2 hu hv he hp,hq⟩
    · rw [ht] at tail
      exact .inr ⟨z,occ,0,T.distance e.1 e.2+o,hz,hfree,by omega,.nil _, .exchange hne h1 h2 hu hv he tail⟩
  | robot h0 h1 h2 tail ih =>
    intro r a b hl hs ht; simp at hl

theorem stationary_or_witness {T : CutTree} {r o a b}
    (h : Primitive T o [] ⟨r,a⟩ ⟨r,b⟩) (ban : Nat→Prop) :
    P2775Blocked.StationarySlides T.distance T.edge r ban o a b ∨
      ∃ z mid i j, ban z ∧ mid z=true ∧ i+j=o ∧
        Primitive T i [] ⟨r,a⟩ ⟨r,mid⟩ ∧ Primitive T j [] ⟨r,mid⟩ ⟨r,b⟩ :=
  stationary_or_witness_aux h ban r a b rfl rfl rfl

-- Extract the final exit board while preserving the already normalized
-- first q-stationary witness. extra returns to s (possibly empty).
theorem window_from_roundtrip {T : CutTree} {s v q z o extra rest h t}
    (R : RoundTrip T s v q (extra++[v,q]++rest) ⟨s,h⟩ t o)
    (hs : T.valid s) (hne : s≠q)
    (lastS : (s::extra).getLast?=some s)
    {mid i j} (stat1 : Primitive T i [] ⟨q,R.a⟩ ⟨q,mid⟩)
    (stat2 : Primitive T j [] ⟨q,mid⟩ ⟨q,R.b⟩)
    (sum : i+j=R.stationaryCost) (hz : mid z=true) :
    Nonempty (Window T s v q s q z ([v,s]++extra) rest ⟨s,h⟩ t o) := by
  have hsuffix : Primitive T R.postCost (extra++([v,q]++rest)) ⟨s,R.b⟩ t := by
    simpa [List.append_assoc] using R.suffixPlan
  rcases hsuffix.split with ⟨w1,aCost,remain,hSum,hExtra,hRest⟩
  rcases hRest.split with ⟨w2,eCost,rCost,hSum2,hExit,hRest'⟩
  have heq : w1.robot=s := by
    have hh := trace_last hExtra
    change (s::extra).getLast?=some w1.robot at hh
    rw [lastS] at hh
    exact (Option.some.inj hh).symm
  have w1eq : w1=⟨s,w1.holes⟩ := by cases w1; simp_all
  have hExit' : Primitive T eCost [v,q] ⟨s,w1.holes⟩ w2 := by rwa [←w1eq]
  have hw1free := P2775BridgeTrace.end_free hExtra R.exit.1
  rcases two_step_normalized hExit' hs hne (heq ▸ hw1free) with
    ⟨p,u,b,eq1,hq,hbefore,hExitMove,hAfter,hs1,hv1,hq1⟩
  rw [←w1eq] at hbefore
  have first : Primitive T i ([v,q]++[]) ⟨s,R.a⟩ ⟨q,mid⟩ := by
    simpa using R.enterPlan.append stat1
  have second : Primitive T (j+aCost+p) (([v,s]++extra)++[v,q]) ⟨q,mid⟩ ⟨q,b⟩ := by
    simpa [List.append_assoc] using ((((stat2.append R.returnPlan).append hExtra).append hbefore).append hExitMove)
  have after : Primitive T (u+rCost) rest ⟨q,b⟩ t := hAfter.append hRest'
  have hValid := (primitive_valid_final hExtra hs R.exitValid)
  have hbValid := (primitive_valid_final hbefore hValid.1 hValid.2).2
  exact ⟨⟨R.a,b,⟨q,mid⟩,R.preCost,i,j+aCost+p,u+rCost,[],[v,s]++extra,
    by have := R.sumCost; omega,rfl,R.prefixPlan,first,second,after,R.entry,⟨hs1,hv1,hq1⟩,hz,R.entryValid,hbValid⟩⟩

#print axioms extract_roundtrip
#print axioms stationary_or_witness
#print axioms window_from_roundtrip
end P2775Concrete
