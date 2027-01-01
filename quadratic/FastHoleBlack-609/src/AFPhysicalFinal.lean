import AFBoard
namespace AFPhysical
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local P2775Temporal
open AFBoard
open AFVirtual (Edit)

theorem edited_scan_strict_budget {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (pre post:List Scan.Layer) (es:List Edit)
    (hr:Scan.rows T s A=pre++rawLayers es++post) (hparent:1∉ids es)
    (t:EntryState) (p f:Nat)
    (off:ArithmeticOffer T s A t p)
    (off':ArithmeticOffer T s (restoredBoard T s A (ids es)) t p)
    (g:Scan.Run t (pre++AFSelection.Actual.editedLayers es++post) f)
    (x:Nat) (hx:A x=true) (hx':restoredBoard T s A (ids es) x=false) :
    ∃ n,SolvesWithin T ⟨s,A⟩ n ∧ n<p+f+T.dep s := by
  let B:=restoredBoard T s A (ids es)
  have vb:=board_valid (s:=s) va (ids es)
  have hmap:=physical_rows_partition T s A vs pre post es hr
  rw [←hmap] at g
  obtain ⟨f',hs,hbound⟩:=g.restore vs ns vb off'
  obtain ⟨D,d,Q,fc,don,good,neg,⟨F,u,k,i,plan,hu,hk,hi,rfl⟩,rfl⟩:=hs
  have hp:=board_parent T s A (ids es) vs ns hparent
  obtain ⟨hpos,htask⟩:=positive_removed_task T s A pre post es hr x hx hx' Q
  obtain ⟨n,hn,hlt⟩:=front_restored_strict_budget vs ns va
    (board_subset T s A (ids es)) hp off don good neg plan hu hk hi hx' hx hpos htask
  have hsol:SolvesWithin T ⟨s,A⟩ n:=
    (arithmetic_budget_iff (W:=⟨s,A⟩) vs va ha n).mpr (Or.inr ⟨ns,hn⟩)
  exact ⟨n,hsol,by omega⟩

-- A direct-entry offer depends only on rearPoints. All deleted centres
-- are positive-layer vertices, so the complete direct-entry price is
-- invariant, not just an upper bound.
theorem rearPoints_unchanged {T:RootedTree} {s:Nat} {A:Holes} {I:List Nat}
    (vs:T.valid s) (ns:s≠T.root) (hI:0∉I):
    rearPoints T s (restoredBoard T s A I)=rearPoints T s A := by
  unfold rearPoints points
  apply List.filter_congr
  intro x hx
  by_cases hb:back T s (T.par s) x=true
  · have hz:level T s x=0:=by
      by_cases hp:0<level T s x
      · have hi:Inside T s (T.par s) x:=(front_level vs ns).mp hp
        simp [back,limb_true.mpr hi] at hb
      · omega
    simp [hb,board_rear_equal T s A I hI x hz]
  · have hb':back T s (T.par s) x=false:=Bool.eq_false_iff.mpr hb
    simp [hb']

theorem lockedPrice_unchanged {T:RootedTree} {s:Nat} {A:Holes} {I:List Nat}
    (vs:T.valid s) (ns:s≠T.root) (hI:0∉I) (l:Nat):
    lockedPrice T s (restoredBoard T s A I) l=lockedPrice T s A l := by
  unfold lockedPrice
  rw [rearPoints_unchanged vs ns hI]

theorem direct_offer_unchanged {T:RootedTree} {s:Nat} {A:Holes} {I:List Nat} {t:EntryState} {p:Nat}
    (vs:T.valid s) (ns:s≠T.root) (hI:0∉I)
    (off:t.need=false∧t.a=0∧t.b=0∧t.l≤(rearPoints T s A).length∧p=lockedPrice T s A t.l):
    ArithmeticOffer T s (restoredBoard T s A I) t p := by
  left
  rw [rearPoints_unchanged vs ns hI,lockedPrice_unchanged vs ns hI]
  exact off


theorem board_back_equal {T:RootedTree} {s:Nat} {A:Holes} {I:List Nat}
    (vs:T.valid s) (ns:s≠T.root) (hI:0∉I) (x:Nat)
    (hx:back T s (T.par s) x=true):
    restoredBoard T s A I x=A x := by
  have hz:level T s x=0:=by
    by_cases hp:0<level T s x
    · have hi:Inside T s (T.par s) x:=(front_level vs ns).mp hp
      simp [back,limb_true.mpr hi] at hx
    · omega
  exact board_rear_equal T s A I hI x hz

theorem points_congr_valid {T:RootedTree} {A B:Holes} {R:Region}
    (h:∀ x,T.valid x→R x=true→A x=B x):
    points T A R=points T B R := by
  unfold points
  apply List.filter_congr
  intro x hx
  by_cases hr:R x=true
  · simp [hr,h x hx hr]
  · have hf:R x=false:=Bool.eq_false_iff.mpr hr
    simp [hf]

theorem choice_congr_valid {T:RootedTree} {A B:Holes} {R:Region}
    (h:∀ x,T.valid x→R x=true→A x=B x) (r m:Nat):
    groupChoice T A R r m=groupChoice T B R r m := by
  unfold groupChoice
  rw [points_congr_valid h,points_congr_valid (A:=fun x=>!A x) (B:=fun x=>!B x) (fun x hv hr=>by change (!A x)=(!B x); rw [h x hv hr])]

theorem volume_congr_valid {T:RootedTree} {A B:Holes} {R:Region}
    (h:∀ x,T.valid x→R x=true→A x=B x):volume T A R=volume T B R := by
  unfold volume
  apply List.countP_congr
  intro x hx
  by_cases hr:R x=true
  · simp [hr,h x hx hr]
  · have hf:R x=false:=Bool.eq_false_iff.mpr hr
    simp [hf]

theorem layout_regions {T:RootedTree} {R C:Region} {u y:Nat} {A B:Holes}
    (lay:Layout T R C u y) (h:∀ x,T.valid x→R x=true→A x=B x):
    (∀ x,T.valid x→limb T u y x=true→A x=B x) ∧
    (∀ x,T.valid x→siblings T u y x=true→A x=B x) ∧
    (∀ x,T.valid x→interior T u y x=true→A x=B x) ∧
    (∀ x,C x=true→A x=B x) := by
  have hY:∀ x,T.valid x→limb T u y x=true→A x=B x:=by
    intro x hv hx
    have hb:=lay.branch x hx
    simp only [minusRegion,Bool.and_eq_true] at hb
    exact h x hv hb.1
  refine ⟨hY,?_,?_,?_⟩
  · intro x hv hx
    have ht:=lay.rest x hv
    rw [hx] at ht
    simp only [minusRegion,Bool.and_eq_true] at ht
    exact h x hv ht.1.1
  · intro x hv hx
    simp only [interior,minusRegion,Bool.and_eq_true] at hx
    exact hY x hv hx.1
  · intro x hx
    obtain ⟨hv,hr⟩:=lay.centers x hx
    exact h x hv hr

theorem otherPoints_congr {T:RootedTree} {s y h:Nat} {A B:Holes}
    (axis:Axis T y s h) (he:∀ x,back T s (T.par s) x=true→A x=B x):
    otherPoints T A y s h=otherPoints T B y s h := by
  unfold otherPoints
  congr 1
  apply List.filter_congr
  intro x hx
  by_cases hg:1<h∧level T y x=h∧x≠s
  · have hb:=axis.is_back (show level T y x≤h by omega)
    simp [hg,he x hb]
  · simp [hg]

theorem forkDepths_congr_layout {T:RootedTree} {s y h m g:Nat} {R C:Region} {A B:Holes}
    (axis:Axis T y s h) (lay:Layout T R C (ascent T y 1) y)
    (he:∀ x,back T s (T.par s) x=true→A x=B x)
    (hr:∀ x,T.valid x→R x=true→back T s (T.par s) x=true):
    forkDepths T A y s h m g=forkDepths T B y s h m g := by
  obtain ⟨hy,hg,hi,hc⟩:=layout_regions lay (fun x hv hx=>he x (hr x hv hx))
  unfold forkDepths forkBins yChoice
  dsimp only
  rw [choice_congr_valid hg,choice_congr_valid hi,otherPoints_congr axis he]

theorem layout_prices_congr {T:RootedTree} {u y m g:Nat} {R C:Region} {A B:Holes}
    (lay:Layout T R C u y) (he:∀ x,T.valid x→R x=true→A x=B x):
    volume T A (limb T u y)=volume T B (limb T u y) ∧
    volume T A (siblings T u y)=volume T B (siblings T u y) ∧
    adjustPrice T A u y m g=adjustPrice T B u y m g ∧
    blockedCount T A C=blockedCount T B C := by
  obtain ⟨hy,hg,hi,hc⟩:=layout_regions lay he
  refine ⟨volume_congr_valid hy,volume_congr_valid hg,?_,?_⟩
  · unfold adjustPrice
    rw [choice_congr_valid hg,choice_congr_valid hi]
  · unfold blockedCount
    exact volume_congr (fun x hx=>by rw [hc x hx])

theorem chainPrice_congr {T:RootedTree} {s u y:Nat} {l:List Nat} {A B:Holes} {R:Region}
    (lay:Layout T R (chainRegion l u) u y) (he:∀ x,T.valid x→R x=true→A x=B x):
    chainPrice T A s l u=chainPrice T B s l u := by
  obtain ⟨hy,hg,hi,hc⟩:=layout_regions lay he
  have hb:blockedList A (l++[u])=blockedList B (l++[u]):=by
    unfold blockedList
    apply List.filter_congr
    intro x hx
    rw [hc x (List.contains_iff_mem.mpr hx)]
  unfold chainPrice
  rw [(layout_prices_congr (m:=0) (g:=0) lay he).2.2.2,hb]


theorem fork_invariant {T:RootedTree} {s y h m g n:Nat} {A B:Holes} {need:Bool}
    (e:ArithmeticFork T s A need y h m g n)
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (he:∀ x,back T s (T.par s) x=true→A x=B x)
    (hp:A (T.par s)=B (T.par s)):
    ArithmeticFork T s B need y h m g n ∧
      forkDepths T A y s h m g=forkDepths T B y s h m g := by
  obtain ⟨_,_,_,ce,_,_,_⟩:=e.entry vs ns
  have ax:Axis T y s h:=(ce.axis vs ns va ha).1
  cases e with
  | @child y vy f cy vol =>
    let lay:=shallow_layout vs ns vy cy
    have hp':∀ x,T.valid x→back T s (T.par s) x=true→A x=B x:=fun x _ h=>he x h
    obtain ⟨hy,hg,hfee,hblock⟩:=layout_prices_congr
      (m:=volume T A (limb T s y)) (g:=volume T A (siblings T s y)) lay hp'
    have e':=ArithmeticFork.child (A:=B) vy f cy (by rwa [←hy])
    rw [←hy,←hg,←hfee] at e'
    refine ⟨e',?_⟩
    have hl:Layout T (back T s (T.par s)) (· == s) (ascent T y 1) y:=by rwa [show ascent T y 1=s from cy.2]
    exact forkDepths_congr_layout ax hl he (fun x _ h=>h)
  | @probe y m g vy np f cy pm cm cg eq =>
    let lay:=shallow_layout vs ns vy cy
    have hp':∀ x,T.valid x→back T s (T.par s) x=true→A x=B x:=fun x _ h=>he x h
    obtain ⟨hy,hg,hfee,hblock⟩:=layout_prices_congr (m:=m) (g:=g) lay hp'
    have e':=ArithmeticFork.probe (A:=B) vy np f cy pm cm cg (by rw [←hy,←hg];exact eq)
    have hprice:forkPrice T A s y m g=forkPrice T B s y m g:=by unfold forkPrice; rw [hy,hfee]
    rw [←hp,←hprice] at e'
    refine ⟨e',?_⟩
    have hl:Layout T (back T s (T.par s)) (· == s) (ascent T y 1) y:=by rwa [show ascent T y 1=s from cy.2]
    exact forkDepths_congr_layout ax hl he (fun x _ h=>h)
  | @deep l u y a r m g deep f cy walk head pm cm cg eq =>
    have val:=Walk.valid_vertices walk vs
    let lay:=deep.layout val head cy
    have down:=deep.down (Descent.last cy)
    rw [List.append_assoc] at down
    change Descent T s (l++[u,y]) y at down
    rw [head] at down
    have ca:Child T.par T.root s a:=by cases down <;> assumption
    have va':T.valid a:=val a (by rw [head];simp)
    have hreg:∀ x,T.valid x→limb T s a x=true→back T s (T.par s) x=true:=fun x _ h=>
      (below_back vs ns va' ca h).1
    have he':∀ x,T.valid x→limb T s a x=true→A x=B x:=fun x hv h=>he x (hreg x hv h)
    obtain ⟨hy,hg,hfee,hblock⟩:=layout_prices_congr (m:=m) (g:=g) lay he'
    have hchain:=chainPrice_congr (s:=s) lay he'
    have hprice:forkPrice T A u y m g=forkPrice T B u y m g:=by unfold forkPrice;rw [hy,hfee]
    have e':=ArithmeticFork.deep (A:=B) deep f cy walk head pm cm cg (by rw [←hblock,←hy,←hg];exact eq)
    rw [←hchain,←hprice] at e'
    refine ⟨e',?_⟩
    have hl:Layout T (limb T s a) (chainRegion l u) (ascent T y 1) y:=by rwa [show ascent T y 1=u from cy.2]
    exact forkDepths_congr_layout ax hl he hreg

theorem arithmetic_offer_unchanged {T:RootedTree} {s:Nat} {A:Holes} {I:List Nat}
    {t:EntryState} {p:Nat}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (h0:0∉I) (h1:1∉I) (off:ArithmeticOffer T s A t p):
    ArithmeticOffer T s (restoredBoard T s A I) t p := by
  rcases off with direct|⟨y,h,m,g,n,r,z,f,hr,hb,had,hprice⟩
  · exact direct_offer_unchanged vs ns h0 direct
  · let B:=restoredBoard T s A I
    have hh:=fork_invariant (B:=B) f vs ns va ha
      (fun x hx=>(board_back_equal vs ns h0 x hx).symm)
      (board_parent T s A I vs ns h1).symm
    exact .inr ⟨y,h,m,g,n,r,z,hh.1,hr,hb,by rwa [←hh.2],by rwa [←hh.2]⟩


theorem scan_center_improves {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (pre post:List Scan.Layer) (es:List Edit)
    (hr:Scan.rows T s A=pre++rawLayers es++post) (hparent:1∉ids es)
    (t:EntryState) (p f:Nat) (off:ArithmeticOffer T s A t p)
    (g:Scan.Run t (pre++AFSelection.Actual.editedLayers es++post) f)
    (x:Nat) (hx:A x=true) (hx':restoredBoard T s A (ids es) x=false) :
    ∃ n,SolvesWithin T ⟨s,A⟩ n ∧ n<p+f+T.dep s := by
  have h0:0∉ids es:=fun h=>by have hh:=deleted_id_in_rows T s A pre post es hr 0 h;omega
  have off':=arithmetic_offer_unchanged vs ns va ha h0 hparent off
  exact edited_scan_strict_budget vs ns va ha pre post es hr hparent t p f off off' g x hx hx'

theorem offer_need_parent_false {T:RootedTree} {s:Nat} {A:Holes} {t:EntryState} {p:Nat}
    (off:ArithmeticOffer T s A t p) (hn:t.need=true):A (T.par s)=false := by
  rcases off with direct|⟨y,h,m,g,n,r,z,f,hr,hb,had,hprice⟩
  · rw [hn] at direct; simp at direct
  · generalize he:t.need=b at f hn
    cases f with
    | child => simp at hn
    | probe => cases hx:A (T.par s) <;> simp_all
    | deep => simp at hn

theorem rows_as_first {T:RootedTree} {s:Nat} {A:Holes} (vs:T.valid s) (ns:s≠T.root):
    ∃ rs,Scan.rows T s A=Scan.row T s A 1::rs ∧ Scan.Consecutive 2 rs := by
  have hp:0<T.dep s:=by have :=T.depth_step _ vs ns;omega
  let k:=T.dep s-1
  have hk:T.dep s=k+1:=by dsimp [k];omega
  let rs:List Scan.Layer:=(List.range' 2 k).map (Scan.row T s A)
  have he:Scan.rows T s A=Scan.row T s A 1::rs:=by
    unfold Scan.rows
    rw [hk,List.range'_succ,List.map_cons]
  have hc:Scan.Consecutive 1 (Scan.rows T s A):=by
    unfold Scan.Consecutive
    rw [Scan.row_indices]
    have hl:(Scan.rows T s A).length=T.dep s:=by simp [Scan.rows]
    rw [hl]
  rw [he] at hc
  exact ⟨rs,he,(Scan.consecutive_cons.mp hc).2⟩

-- Complete normalized AF suffix after virtual recovery. The true
-- first-probe branch is restored using AFProbe.probe_budget_iff;
-- no mandatory centre is added or removed at layer 1.
theorem full_af_deleted_center_improves {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (pre post:List Scan.Layer) (es:List Edit)
    (hr:Scan.rows T s A=pre++rawLayers es++post) (hparent:1∉ids es)
    (t:EntryState) (p f:Nat) (off:ArithmeticOffer T s A t p) (hb:t.b≤0)
    (g:∃ c≤(f:Int),P2775Temporal.AFBridge.Run
      (if t.need then P2775Temporal.AFBridge.norm (P2775Temporal.AFBridge.probeSeed t)
       else P2775Temporal.AFBridge.norm t)
      (pre++AFSelection.Actual.editedLayers es++post) c)
    (x:Nat) (hx:A x=true) (hx':restoredBoard T s A (ids es) x=false) :
    ∃ n,SolvesWithin T ⟨s,A⟩ n ∧ n<p+f+T.dep s := by
  have h0:0∉ids es:=fun h=>by have hh:=deleted_id_in_rows T s A pre post es hr 0 h;omega
  have off':=arithmetic_offer_unchanged vs ns va ha h0 hparent off
  by_cases hn:t.need=true
  · let B:=restoredBoard T s A (ids es)
    have hmap:=physical_rows_partition T s A vs pre post es hr
    obtain ⟨rs,he,horder⟩:=rows_as_first (A:=B) vs ns
    have hfirst:(Scan.row T s B 1).realHole=false:=by
      have hp:=offer_need_parent_false off' hn
      simpa [Scan.row] using hp
    have hg:∃ c≤(f:Int),P2775Temporal.AFBridge.Run
        (P2775Temporal.AFBridge.norm (P2775Temporal.AFBridge.probeSeed t)) (Scan.row T s B 1::rs) c:=by
      rw [←he,hmap]
      simpa [hn] using g
    have hgr:∃ c≤(f:Int),P2775Temporal.AFBridge.GreedyRun
        (P2775Temporal.AFBridge.norm (P2775Temporal.AFBridge.probeSeed t)) (Scan.row T s B 1::rs) c:=
      (P2775Temporal.AFBridge.greedy_budget_iff (P2775Temporal.AFBridge.norm_valid _) _).mp hg
    obtain ⟨c,hc,run⟩:=(P2775Temporal.AFBridge.probe_budget_iff hn hb hfirst rfl horder f).mpr hgr
    rw [←he,hmap] at run
    obtain ⟨n,hsol,hl⟩:=scan_center_improves vs ns va ha pre post es hr hparent t p c off run x hx hx'
    exact ⟨n,hsol,by omega⟩
  · have hn':t.need=false:=Bool.eq_false_iff.mpr hn
    have hg:∃ c≤(f:Int),P2775Temporal.AFBridge.Run (P2775Temporal.AFBridge.norm t)
      (pre++AFSelection.Actual.editedLayers es++post) c:=by simpa [hn'] using g
    obtain ⟨c,hc,run⟩:=(P2775Temporal.AFBridge.norm_budget_iff hn' f).mpr hg
    obtain ⟨n,hsol,hl⟩:=scan_center_improves vs ns va ha pre post es hr hparent t p c off run x hx hx'
    exact ⟨n,hsol,by omega⟩

end AFPhysical

#print axioms AFPhysical.edited_scan_strict_budget
#print axioms AFPhysical.rearPoints_unchanged
#print axioms AFPhysical.lockedPrice_unchanged
#print axioms AFPhysical.direct_offer_unchanged
#print axioms AFPhysical.board_back_equal
#print axioms AFPhysical.points_congr_valid
#print axioms AFPhysical.choice_congr_valid
#print axioms AFPhysical.volume_congr_valid
#print axioms AFPhysical.layout_regions
#print axioms AFPhysical.otherPoints_congr
#print axioms AFPhysical.forkDepths_congr_layout
#print axioms AFPhysical.layout_prices_congr
#print axioms AFPhysical.chainPrice_congr
#print axioms AFPhysical.fork_invariant
#print axioms AFPhysical.arithmetic_offer_unchanged
#print axioms AFPhysical.scan_center_improves
#print axioms AFPhysical.offer_need_parent_false
#print axioms AFPhysical.rows_as_first
#print axioms AFPhysical.full_af_deleted_center_improves

