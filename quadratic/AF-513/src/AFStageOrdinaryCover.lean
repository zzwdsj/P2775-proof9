import AFStageNormalizeCover
namespace AFStageOrdinaryCover
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFMain AFProgress AFMainLocal AFPrice AFPricePhysical
open AFZeroSmall (LayerUnit layerRows layerWeight beforeAt afterAt thresholdAt)
open AFReadyDispatch AFPhysicalBatch AFStageReady AFStageGeometry AFStageHighCover
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem unit_prefix_geometry (L:AFSourceLayout.Layout) (i:Nat) (hi:i<L.units.length) (h8:8≤i):
    ∃ earlier old, beforeAt L.leading L.units i=earlier++layerRows old∧
      old.length=8∧(∀ u∈old,u.real)∧
      thresholdAt 0 L.units i=8*(1+(layerWeight old+L.units[i].weight:Int)):=by
  let old:=(L.units.take i).drop (i-8)
  let earlier:=L.leading++layerRows ((L.units.take i).take (i-8))
  have he:beforeAt L.leading L.units i=earlier++layerRows old:=by
    unfold beforeAt earlier old
    rw [List.append_assoc,←AFZeroSmall.layerRows_append,List.take_append_drop]
  have hh:=AFZeroSmall.threshold_window (n:=0) hi h8
  exact ⟨earlier,old,he,hh.1,fun u hu=>L.unitsReal u (List.mem_of_mem_take (List.mem_of_mem_drop hu)),hh.2⟩

theorem actual_unit_rows (L:AFSourceLayout.Layout) (i:Nat) (hi:i<L.units.length):
    afterAt L.units L.terminal i=L.units[i].rows++layerRows (L.units.drop (i+1))++[L.terminal]:=by
  rw [afterAt,suffix_cons_units L i hi];rfl

theorem actual_unit_prefix (L:AFSourceLayout.Layout) (i:Nat) (hi:i<L.units.length):
    beforeAt L.leading L.units i++L.units[i].rows=beforeAt L.leading L.units (i+1):=by
  unfold beforeAt
  rw [List.take_succ_eq_append_getElem hi,AFZeroSmall.layerRows_append,List.append_assoc]
  simp [layerRows]

theorem site_anchor_small_growth {T:RootedTree} {s B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e:Entry}
    (eq:L.rows=rows T s A) (vs:T.valid s) (va:ValidHoles T.cutTree A) (hi:i<L.units.length)
    (h:Good T s A L.cuts B (L.offset+(i+1),e))
    (small:key e.state≤thresholdAt T.vertices.length L.units i+3*L.units[i].weight):
    siteReady T s A L B (i+1) e:=by
  left
  refine ⟨(site_anchor _ _ _ _).mpr ?_,h⟩
  by_cases last:i+1=L.units.length
  · exact .inr (.inr (.inr (.inr (by simp [first,last]))))
  have next:i+1<L.units.length:=by omega
  by_cases low:key e.state≤thresholdAt T.vertices.length L.units (i+1)
  · exact .inr (.inr (.inl low))
  have nonneg:0≤thresholdAt T.vertices.length L.units (i+1):=by unfold thresholdAt;split <;> omega
  have kp:1≤(key e.state).toNat:=by omega
  have kcap:key e.state≤(T.vertices.length:Int):=AFZeroSmall.good_stock_cap eq vs va h
  have kn:(key e.state).toNat≤T.vertices.length:=by omega
  let sch:=layoutSchedule T.vertices.length L
  obtain ⟨u,ur,uw,_,_⟩:=layout_schedule_fields T.vertices.length L i hi
  have th:=actual_threshold_exact T.vertices.length L i u hi ur
  have bound:(key e.state).toNat≤u.T+3*u.w:=by omega
  have pf:=end_stock_after_natural T.vertices.length (key e.state).toNat sch kp kn i
    (by simpa [sch,layout_schedule_length] using next) u ur bound
  exact .inr (.inr (.inr (.inr (by unfold first;apply decide_eq_true;right;change 0<endForStock T.vertices.length sch (i+1) (key e.state).toNat;omega))))

theorem site_anchor_closed {T:RootedTree} {s B i j:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e old:Entry}
    (eq:L.rows=rows T s A) (vs:T.valid s) (va:ValidHoles T.cutTree A) (hi:i<L.units.length)
    (hj:j≤L.units.length) (jp:0<j)
    (endEq:endForStock T.vertices.length (layoutSchedule T.vertices.length L) i (key old.state).toNat=j)
    (same:key e.state=key old.state) (kp:1≤(key old.state).toNat)
    (h:Good T s A L.cuts B (L.offset+j,e)):
    siteReady T s A L B j e:=by
  left
  refine ⟨(site_anchor _ _ _ _).mpr ?_,h⟩
  by_cases last:j=L.units.length
  · exact .inr (.inr (.inr (.inr (by simp [first,last]))))
  have next:j<L.units.length:=by omega
  have kcap:key e.state≤(T.vertices.length:Int):=AFZeroSmall.good_stock_cap eq vs va h
  have kn:(key old.state).toNat≤T.vertices.length:=by omega
  let sch:=layoutSchedule T.vertices.length L
  have pf:=end_stock_after_closed T.vertices.length (key old.state).toNat sch kp kn i j
    (by simpa [sch,layout_schedule_length] using hi) jp endEq (by simpa [sch,layout_schedule_length] using next)
  rw [←same] at pf
  exact .inr (.inr (.inr (.inr (by unfold first;apply decide_eq_true;right;change 0<endForStock T.vertices.length sch j (key e.state).toNat;omega))))

theorem site_anchor_debt {T:RootedTree} {s B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e:Entry}
    (h:Good T s A L.cuts B (L.offset+i,e)) (b:e.state.b≤32):siteReady T s A L B i e:=
  .inl ⟨(site_anchor _ _ _ _).mpr (.inr (.inr (.inr (.inl b)))),h⟩

theorem site_short_of_run {T:RootedTree} {s B i:Nat} {A:Holes} {L:AFSourceLayout.Layout} {e:Entry}
    (hi:i<L.units.length) (h:Short T s A L.cuts (policy T.vertices.length L) B (L.offset+i,e)):
    ∃ n,AFHighClass.UnitShort e.state L.units[i] (L.units.drop (i+1)) L.terminal n∧e.cost+n+T.dep s≤B:=by
  obtain ⟨_,qs,w,c,tail,d,tr,zero,rows,stations,win,run,bound⟩:=h
  refine ⟨c+d,⟨qs,tail,w,c,d,?_,tr,zero,stations,?_,run,rfl⟩,by change e.cost+c+d+T.dep s≤B at bound;omega⟩
  · rw [AFSourceLayout.site_post L i (by omega),actual_unit_rows L i hi] at rows
    exact rows.symm
  · unfold policy AFSourceLayout.Layout.policy at win
    have h:L.offset+i-L.offset=i:=by omega
    simp only [h] at win
    rw [suffix_cons_units L i hi] at win
    exact win
theorem ordinary_unit_real {T:RootedTree} {s:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    {i:Nat} (hi:i<L.units.length) {fs:List Lab} {n P:Nat} {R:Int}
    (ctx:UnitInputs L.units[i] (L.units.drop (i+1)) L.terminal fs n P R)
    (real:∀ v∈fs,RealEntry T s A (beforeAt L.leading L.units i) (asEntry v)):
    ∀ z∈unitDo L.units[i] (L.units.drop (i+1)) L.terminal fs R,
      RealEntry T s A (beforeAt L.leading L.units (i+1)) (asEntry z):=by
  intro z zm
  have hr:=AFOrdinaryComplete.ordinary_real L.units[i].station L.units[i].corridor
    (layerRows (L.units.drop (i+1))++[L.terminal]) fs n P R ctx.all
    (unit_sta (ctx.real _ (List.mem_cons_self ..))) ctx.midHcap ctx.midTcap ctx.endHcap ctx.endTcap
    (unit_ord (ctx.real _ (List.mem_cons_self ..))) real z zm
  rw [←actual_unit_prefix L i hi]
  exact hr

set_option maxHeartbeats 800000 in
theorem ordinary_progress {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (hi:e.index<L.units.length) (P:Nat)
    (ctx:UnitInputs L.units[e.index] (L.units.drop (e.index+1)) L.terminal e.kept T.vertices.length P AFHighActual.R)
    (word:∀ v∈e.kept,Bridge.Word v.c) (nonneg:∀ v∈e.kept,0≤v.c)
    (real:∀ v∈e.kept,RealEntry T s A (beforeAt L.leading L.units e.index) (asEntry v))
    (v:Lab) (vm:v∈e.kept) (opt:AFGlobal.PhysicalOpt T s A B)
    (ready:siteReady T s A L B e.index (asEntry v)):
    (∃ z∈unitDo L.units[e.index] (L.units.drop (e.index+1)) L.terminal e.kept AFHighActual.R,
      siteReady T s A L B (e.index+1) (asEntry z))∨
    ∃ z∈computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
      (fun t=>geometryFromSlice t (layoutSlice L t)),
      e.index<z.dst∧z.dst≤L.units.length∧siteReady T s A L B z.dst (entry z.state):=by
  let i:=e.index
  let N:=T.vertices.length
  let cur:=L.units[i]
  let rest:=L.units.drop (i+1)
  let sch:=layoutSchedule N L
  have i0:i<sch.length:=by simpa [sch,layout_schedule_length] using hi
  have iNext:i+1≤L.units.length:=by omega
  have good:=ready_good ready
  obtain ⟨_,cost,run0,bound⟩:=good
  have run:P2775Temporal.AFBridge.Run v.v (cur.rows++layerRows rest++[L.terminal]) cost:=by
    rw [AFSourceLayout.site_post L i (by omega),actual_unit_rows L i hi] at run0
    exact run0
  have bd:v.c+cost+T.dep s≤B:=bound
  have kcap:key v.v≤(N:Int):=(ctx.all.2.1 v vm).1
  have valid:Valid v.v:=ctx.all.1 v vm
  obtain ⟨c,cc,g⟩:=greedy_complete run valid (by simp [Dom])
  have postGood:∀ z∈unitDo cur rest L.terminal e.kept AFHighActual.R,∀ n,P2775Temporal.AFBridge.Run z.v (layerRows rest++[L.terminal]) n→
      z.c+n≤v.c+cost→Good T s A L.cuts B (L.offset+(i+1),asEntry z):=by
    intro z zm n rn cn
    apply (site_good T s A L B (i+1) iNext _).mpr
    exact ⟨ordinary_unit_real hi ctx real z zm,n,rn,by change z.c+n+T.dep s≤B;omega⟩
  have lowReady:∀ z∈unitDo cur rest L.terminal e.kept AFHighActual.R,∀ n,P2775Temporal.AFBridge.Run z.v (layerRows rest++[L.terminal]) n→
      z.c+n≤v.c+cost→(z.v.b≤32∨∃ nxt more,rest=nxt::more∧AFHighClass.UnitShort z.v nxt more L.terminal n)→
      siteReady T s A L B (i+1) (asEntry z):=by
    intro z zm n rn cn either
    rcases either with low|⟨nxt,more,he,short⟩
    · exact site_anchor_debt (postGood z zm n rn cn) low
    · change rest=nxt::more at he
      have hn:i+1<L.units.length:=by
        by_cases hh:i+1<L.units.length
        · exact hh
        · exfalso
          have emp:rest=[]:=by dsimp [rest];exact List.drop_of_length_le (by omega)
          rw [emp] at he
          contradiction
      have hcons:=suffix_cons_units L (i+1) hn
      change rest=L.units[i+1]::L.units.drop (i+1+1) at hcons
      rw [he] at hcons
      obtain ⟨h₁,h₂⟩:=List.cons.inj hcons
      subst nxt
      subst more
      exact site_short hn (ordinary_unit_real hi ctx real z zm) short (by change z.c+n+T.dep s≤B;omega)
  by_cases small:key v.v≤thresholdAt N L.units i
  · obtain ⟨z,zm,n,rn,cn,growth⟩:=unit_small_stock ctx vm small g
    exact .inl ⟨z,zm,site_anchor_small_growth eq vs va hi (postGood z zm n rn (by omega)) growth⟩
  have h8:8≤i:=by
    by_cases bad:i<8
    · have ht:thresholdAt N L.units i=N:=by simp [thresholdAt,bad]
      omega
    · omega
  obtain ⟨earlier,old,hpre,hold,hreal,th0⟩:=unit_prefix_geometry L i hi h8
  have th:thresholdAt N L.units i=8*(1+(layerWeight old+cur.weight:Int)):=by
    have h:thresholdAt N L.units i=thresholdAt 0 L.units i:=by simp [thresholdAt,show ¬i<8 by omega]
    exact h.trans th0
  have high:8*(1+(layerWeight old+cur.weight:Int))<key v.v:=by omega
  have rowsAll:rows T s A=beforeAt L.leading L.units i++(cur.rows++layerRows rest++[L.terminal]):=by
    have src:=AFSourceLayout.rows_eq L
    rw [eq] at src
    rw [←actual_unit_rows L i hi,AFZeroSmall.cut_partition]
    exact src
  have shortOut:∀ c,AFHighClass.UnitShort v.v cur rest L.terminal c→v.c+c+T.dep s≤B→
    ∃ z∈unitDo cur rest L.terminal e.kept AFHighActual.R,siteReady T s A L B (i+1) (asEntry z):=by
    intro c short fee
    obtain ⟨z,zm,n,rn,cn,cat⟩:=unit_short_high vs ns va ha ctx vm (real v vm) old hpre hold hreal rowsAll opt short fee high
    -- The original optimum's affordable budget fixes the remaining total cost;
    -- use the direct good witness rather than comparing two arbitrary optima.
    have good':Good T s A L.cuts B (L.offset+(i+1),asEntry z):=by
      apply (site_good T s A L B (i+1) iNext _).mpr
      exact ⟨ordinary_unit_real hi ctx real z zm,n,rn,by change z.c+n+T.dep s≤B;omega⟩
    rcases cat with low|⟨nxt,more,he,sh⟩
    · exact ⟨z,zm,site_anchor_debt good' low⟩
    · change rest=nxt::more at he
      have hn:i+1<L.units.length:=by
        by_cases hh:i+1<L.units.length
        · exact hh
        · exfalso
          have emp:rest=[]:=by dsimp [rest];exact List.drop_of_length_le (by omega)
          rw [emp] at he
          contradiction
      have hcons:=suffix_cons_units L (i+1) hn
      change rest=L.units[i+1]::L.units.drop (i+1+1) at hcons
      rw [he] at hcons
      obtain ⟨h₁,h₂⟩:=List.cons.inj hcons
      subst nxt
      subst more
      exact ⟨z,zm,site_short hn (ordinary_unit_real hi ctx real z zm) sh (by change z.c+n+T.dep s≤B;omega)⟩
  rcases ready with ⟨anchor,good'⟩|short
  · by_cases low:v.v.b≤32
    · obtain ⟨z,zm,n,rn,cn,cat⟩:=unit_high_low_debt vs ns va ha ctx vm (real v vm) old hpre hold hreal rowsAll opt g (by omega) low L.terminalStop high
      exact .inl ⟨z,zm,lowReady z zm n rn (by omega) cat⟩
    · have anchor':Anchor (policy N L) L.cuts (L.offset+i,asEntry v):=anchor
      rw [site_anchor] at anchor'
      have ftrue:first N L i (key v.v)=true:=by
        rcases anchor' with a|a|a|a|a
        · have hie:i=0:=by omega
          omega
        · rw [AFSourceLayout.site_count] at a;omega
        · exact False.elim (small a)
        · exact False.elim (low a)
        · exact a
      have endp:0<endForStock N sch i (key v.v).toNat:=by
        unfold first at ftrue
        simp only [decide_eq_true_eq] at ftrue
        exact ftrue.resolve_left (by omega)
      have kp:1≤(key v.v).toNat:=by omega
      have kn:(key v.v).toNat≤N:=by omega
      obtain ⟨K,Km,b,bm,bfirst,blast,_,_⟩:=end_stock_nonzero N sch i (key v.v).toNat _ i0 kp kn endp rfl
      have kpK:1≤K∧K≤N:=(scale_props N).1 K Km
      have Kbudget:= (budget_spec N K kpK.2 kpK.1).2.1
      have bb:=partition_bounds (schedule_partition Kbudget sch).1 b bm
      have endbound:i<endForStock N sch i (key v.v).toNat∧endForStock N sch i (key v.v).toNat≤L.units.length:=by
        rw [←blast,←bfirst]
        simpa [sch,layout_schedule_length] using bb
      have sm:smallStock sch i v=false:=by
        unfold smallStock
        obtain ⟨u,ur,_,_,_⟩:=layout_schedule_fields N L i hi
        have ht:=actual_threshold_exact N L i u hi ur
        change decide (key v.v≤((layoutSchedule N L).map SchedUnit.T).getD i 0)=false
        simp [List.getD,ur,ht,small]
      have endMatch:stageEnd N sch i v=endForStock N sch i (key v.v).toNat:=by simp [stageEnd,sm]
      have zsmall:AFProgressNormalize.ZeroSmall T s A L.cuts (policy N L) (L.offset+i) B:=by
        apply AFZeroSmall.zero_small_all_stations (C:=L.cuts) (P:=policy N L) eq vs ns va ha opt L.leading L.units L.terminal L.unitsReal hi
        · exact AFSourceLayout.site_prefix L i (by omega)
        · exact AFSourceLayout.site_post L i (by omega)
        · change thresholdAt N L.units (L.offset+i-L.offset)=thresholdAt N L.units i
          rw [show L.offset+i-L.offset=i by omega]
      have lock:0<v.v.l:=by
        by_cases h:v.v.l=0
        · have contra:=zsmall (asEntry v) good' h
          unfold policy AFSourceLayout.Layout.policy at contra
          simp only [show L.offset+i-L.offset=i by omega,Prod.fst] at contra
          exact False.elim (small contra)
        · have :=valid.2.1
          omega
      by_cases el:segmentEligible N sch i v=true
      · rcases AFStageHighCover.active_ticket_cover vs ns va ha nmax L eq e hi ctx.all.1 word nonneg real v vm kcap el
          (by rwa [actual_unit_rows L i hi]) opt bd with sh|⟨z,zm,zlt,zcap,zreal,cat⟩
        · exact .inl (shortOut cost sh bd)
        · right
          refine ⟨z,zm,zlt,zcap,?_⟩
          rcases cat with ⟨loc,kEq,m,zrun,zfee⟩|⟨hj,m,sh,fee⟩
          · have gd:Good T s A L.cuts B (L.offset+z.dst,entry z.state):=
              (site_good T s A L B z.dst zcap _).mpr ⟨zreal,m,zrun,zfee⟩
            rcases loc with endEq|low
            · have ee:endForStock N sch i (key (asEntry v).state).toNat=z.dst:=by
                change _=stageEnd N sch i v at endEq
                rw [endMatch] at endEq
                exact endEq.symm
              exact site_anchor_closed (T:=T) (s:=s) (A:=A) (B:=B) (L:=L) (i:=i) (j:=z.dst) (e:=entry z.state) (old:=asEntry v) eq vs va hi zcap (by omega) ee kEq kp gd
            · exact site_anchor_debt gd low
          · exact site_short hj zreal sh fee
      · have en:¬i+1<stageEnd N sch i v∨v.v.a<2:=by
          unfold segmentEligible at el
          simp only [decide_eq_true_eq] at el
          by_cases h:i+1<stageEnd N sch i v
          · right
            by_cases ha:2≤v.v.a
            · exact False.elim (el ⟨h,by omega,ha,lock⟩)
            · omega
          · exact .inl h
        rcases en with single|smallA
        · have endEq:endForStock N sch i (key v.v).toNat=i+1:=by rw [endMatch] at single;omega
          obtain ⟨z,zm,n,rn,cn,cat⟩:=unit_high_singleton vs ns va ha ctx vm (real v vm) old hpre hold hreal rowsAll opt g (by omega) L.terminalStop high
          left
          refine ⟨z,zm,?_⟩
          rcases cat with same|cat
          · exact site_anchor_closed (T:=T) (s:=s) (A:=A) (B:=B) (L:=L) (i:=i) (j:=i+1) (e:=asEntry z) (old:=asEntry v) eq vs va hi iNext (by omega) endEq same kp (postGood z zm n rn (by omega))
          · exact lowReady z zm n rn (by omega) cat
        · by_cases nextsmall:key v.v≤thresholdAt N L.units (i+1)∨i+1=L.units.length
          · obtain ⟨z,zm,n,rn,cn,cat⟩:=unit_high_singleton vs ns va ha ctx vm (real v vm) old hpre hold hreal rowsAll opt g (by omega) L.terminalStop high
            left
            refine ⟨z,zm,?_⟩
            rcases cat with same|cat
            · left
              refine ⟨(site_anchor _ _ _ _).mpr ?_,postGood z zm n rn (by omega)⟩
              rcases nextsmall with low|last
              · exact .inr (.inr (.inl (by change key z.v≤thresholdAt N L.units (i+1);rwa [same])))
              · exact .inr (.inr (.inr (.inr (by unfold first;apply decide_eq_true;left;exact last))))
            · exact lowReady z zm n rn (by omega) cat
          · have hn:i+1<L.units.length:=by omega
            let nxt:=L.units[i+1]
            let more:=L.units.drop (i+1+1)
            have hrest:rest=nxt::more:=suffix_cons_units L (i+1) hn
            have hc:UnitInputs cur (nxt::more) L.terminal e.kept N P AFHighActual.R:=by rwa [←hrest]
            obtain ⟨earlier',old',hpre',hold',hreal',th'⟩:=unit_prefix_geometry L (i+1) hn (by omega)
            have nextPre:beforeAt L.leading L.units i++cur.rows=earlier'++layerRows old':=by rw [actual_unit_prefix L i hi,hpre']
            have high':8*(1+(layerWeight old'+nxt.weight:Int))<key v.v:=by
              have h:thresholdAt N L.units (i+1)=thresholdAt 0 L.units (i+1):=by simp [thresholdAt,show ¬i+1<8 by omega]
              have hh:=h.trans th'
              have hlow:thresholdAt N L.units (i+1)<key v.v:=by omega
              exact (by rwa [←hh])
            have gg:GreedyRun v.v (cur.rows++layerRows (nxt::more)++[L.terminal]) c:=by rwa [←hrest]
            have rowsAll':rows T s A=beforeAt L.leading L.units i++(cur.rows++layerRows (nxt::more)++[L.terminal]):=by rwa [←hrest]
            obtain ⟨z,zm,n,rn,cn,cat⟩:=unit_high_small_a_next vs ns va ha hc vm (real v vm) old old' hpre hold hreal nextPre hold' hreal' rowsAll' opt gg (by omega) L.terminalStop high high' smallA
            rw [←hrest] at zm rn
            exact .inl ⟨z,zm,lowReady z zm n rn (by omega) (cat.imp id (fun s=>⟨nxt,more,hrest,s⟩))⟩
  · obtain ⟨c,sh,fee⟩:=site_short_of_run hi short
    exact .inl (shortOut c sh fee)

#print axioms ordinary_unit_real
#print axioms ordinary_progress
#print axioms unit_prefix_geometry
#print axioms actual_unit_rows
#print axioms actual_unit_prefix
#print axioms site_anchor_small_growth
#print axioms site_anchor_closed
#print axioms site_anchor_debt
#print axioms site_short_of_run
end AFStageOrdinaryCover
