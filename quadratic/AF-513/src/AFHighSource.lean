import AFShortAny
namespace AFHighSource
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical AFMain AFProgress AFZeroSmall
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

-- Every cropped continuation of a real globally optimal answer is optimal
-- at its actual inherited state. Cost is compared with the real board.
theorem real_tail_opt {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre post:List Layer} {e:Entry} {c:Int}
    (rowsEq:rows T s A=pre++post) (he:RealEntry T s A pre e) (g:Run e.state post c)
    (opt:AFGlobal.PhysicalOpt T s A B) (bound:e.cost+c+T.dep s≤B):
    AFShort.OptimalFrom e.state post c:=by
  intro d h
  obtain ⟨n,hs,hcost⟩:=physical_from_real_entry vs ns va ha rowsEq he h
  have hmin:=opt n hs
  omega

theorem layer_weight_eq (qs:List Raw):AFShort.weight qs=((qs.map Raw.r).map AFShort.localWeight).sum:=by
  induction qs with
  | nil=>rfl
  | cons q qs ih=>simp [AFShort.weight,ih]

theorem layer_unit_weight (u:LayerUnit) (h:u.real):
    (u.rows.map AFShort.localWeight).sum=u.weight:=by
  have hh:∀ r∈u.corridor,r.side=[]:=fun r hr=>(h.2.2 r hr).2.2
  have hlen:∀ xs:List Layer,(∀ r∈xs,r.side=[])→(xs.map AFShort.localWeight).sum=xs.length:=by
    intro xs hs
    induction xs with
    | nil=>rfl
    | cons q xs ih=>
      have hq:=hs q (by simp)
      have htail:=ih (fun r hr=>hs r (by simp [hr]))
      simp [AFShort.localWeight,hq] at htail ⊢
      omega
  have k:=hlen u.corridor hh
  simp [LayerUnit.rows,LayerUnit.weight,AFShort.localWeight] at k ⊢
  omega

theorem current_prefix_weight (u:LayerUnit) (h:u.real) {qs:List Raw}
    (hp:∃ tail:List Layer,u.rows=qs.map Raw.r++tail):
    AFShort.weight qs≤u.weight:=by
  obtain ⟨tail,he⟩:=hp
  have hfull:=layer_unit_weight u h
  rw [he,List.map_append] at hfull
  have sum_append (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum:=by
    induction xs with
    | nil=>simp
    | cons x xs ih=>simp [ih,Nat.add_assoc]
  rw [sum_append] at hfull
  rw [layer_weight_eq]
  omega

theorem old_first_station {old:List LayerUnit} {qs:List Raw}
    (h:qs.map Raw.r=layerRows old) (real:∀ u∈old,u.real) (len:0<old.length):
    ∃ q rest,qs=q::rest∧1≤q.r.canStop∧q.r.terminal=false:=by
  cases old with
  | nil=>simp at len
  | cons u old=>
    have hu:=real u (by simp)
    cases qs with
    | nil=>simp [layerRows,LayerUnit.rows] at h
    | cons q qs=>
      have hq:q.r=u.station:=by
        change q.r::qs.map Raw.r=u.station::(u.corridor++layerRows old) at h
        exact (List.cons.inj h).1
      refine ⟨q,qs,rfl,?_,?_⟩
      · rw [hq,hu.1];omega
      · rw [hq];exact hu.2.1

-- The actual nine-unit interval: cut any physical incoming history
-- before the last eight units. No assumption on that history's greedy
-- spends is used in the shortage exchange.
theorem shortage_zero_actual {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {e:Entry}
    (he:RealEntry T s A pre e) (old:List LayerUnit) (cur:LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8)
    (hreal:∀ u∈old,u.real) (hcur:cur.real)
    {xs ys:List Raw} {f:Raw} {atf endState:State} {c d:Int}
    (hf:RawTrace e.state xs atf c) (gf:LegalAF f.r atf f.p f.x)
    (post:RawTrace (out f.r atf f.p f.x) ys endState d) (fin:Finished endState)
    (hcurrent:∃ tail:List Layer,cur.rows=xs.map Raw.r++f.r::tail)
    (rowsEq:rows T s A=pre++(xs++f::ys).map Raw.r)
    (opt:AFGlobal.PhysicalOpt T s A B)
    (bound:e.cost+c+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+d+T.dep s≤B)
    (high:8*(1+(layerWeight old+cur.weight:Int))<AFShort.stock e.state)
    (short:atf.a<AFShort.demand f.p):
    0∈AFShort.debtOutputs atf (f::ys.take 4):=by
  obtain ⟨entry,p,qs,cc,off,hqs,tr,hcost⟩:=he
  rw [hpre] at hqs
  obtain ⟨preRaw,oldRaw,heq,hp,ho⟩:=map_raw_split hqs
  rw [heq] at tr
  obtain ⟨u,a,b,ht,hu,hcc⟩:=AFSelection.Actual.raw_split tr
  obtain ⟨oldUnits,hunit,hlen,hweight,hr⟩:=actual_unit_split old oldRaw ho hreal
  have oldlen:8≤oldRaw.length:=by
    have hh:=AFUnit.units_len oldUnits
    rw [hunit,hlen,hold] at hh
    exact hh
  have hwold:AFShort.weight oldRaw=layerWeight old:=by
    have hh:=AFUnit.all_weight oldUnits hr
    change AFShort.weight (AFUnit.allRows oldUnits)=_ at hh
    rwa [hunit,hweight] at hh
  obtain ⟨q,ts,heq',hq,htq⟩:=old_first_station ho hreal (by omega)
  have hxw:AFShort.weight xs≤cur.weight:=current_prefix_weight cur hcur (by obtain ⟨tail,he⟩:=hcurrent;exact ⟨f.r::tail,he⟩)
  have joined:=AFShort.rawTrace_append hu hf
  rw [heq'] at joined
  change RawTrace u (q::(ts++xs)) atf (b+c) at joined
  have hm:0<(ts++xs).length:=by
    rw [heq'] at oldlen
    simp at oldlen ⊢
    omega
  have hW:AFShort.weight (q::(ts++xs))≤layerWeight old+cur.weight:=by
    have he: q::(ts++xs)=oldRaw++xs:=by rw [heq'];rfl
    rw [he,AFShort.weight_append,hwold]
    omega
  have bs:q::(ts++xs)=oldRaw++xs:=by rw [heq'];rfl
  have preReal:RealEntry T s A earlier ⟨u,p+a⟩:=⟨entry,p,preRaw,a,off,hp,ht,rfl⟩
  have endrun:=AFSelection.Actual.raw_to_run post fin
  have suffixRun:Run atf ((f::ys).map Raw.r) ((fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+d):=.cons gf endrun
  have whole:=AFShort.rawTrace_append_run joined suffixRun
  have heRows:rows T s A=earlier++((q::(ts++xs)++f::ys).map Raw.r):=by
    rw [rowsEq,hpre,bs]
    simp [ho,List.map_append,List.append_assoc]
  have eqRow:((q::(ts++xs)).map Raw.r++(f::ys).map Raw.r)=(q::(ts++xs)++f::ys).map Raw.r:=by simp
  rw [eqRow] at whole
  have hbound:(p:Int)+a+((b+c)+((fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+d))+T.dep s≤B:=by omega
  have hoPt:=real_tail_opt vs ns va ha heRows preReal whole opt hbound
  have hoPt':AFShort.OptimalFrom u ((q::(ts++xs)++f::ys).map Raw.r)
    ((b+c)+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+d):=by
    change (∀ k,Run u _ k→_≤k) at hoPt ⊢
    intro k hk
    have hh:=hoPt k hk
    omega
  exact AFShort.high_window_zero_in_five_any joined hu bs (layerWeight old+cur.weight) hW high gf post fin hoPt' hq htq hm short

#print axioms real_tail_opt
#print axioms current_prefix_weight
#print axioms shortage_zero_actual

theorem actual_one_unit (u:LayerUnit) (qs:List Raw)
    (he:qs.map Raw.r=u.rows) (hr:u.real):
    ∃ w:AFUnit.Unit,w.rows=qs∧w.real∧w.w=u.weight:=by
  cases qs with
  | nil=>simp [LayerUnit.rows] at he
  | cons q qs=>
    have hq:q.r=u.station:=(List.cons.inj he).1
    have hrest:qs.map Raw.r=u.corridor:=(List.cons.inj he).2
    let w:AFUnit.Unit:=⟨q,qs⟩
    refine ⟨w,rfl,?_,?_⟩
    · refine ⟨by simpa [w,hq] using hr.1,by simpa [w,hq] using hr.2.1,?_⟩
      intro t ht
      have hm:t.r∈u.corridor:=by rw [←hrest];exact List.mem_map.mpr ⟨t,ht,rfl⟩
      exact hr.2.2 _ hm
    · have hl:=congrArg List.length hrest
      simp at hl
      simp [w,AFUnit.Unit.w,AFUnit.Unit.rows,LayerUnit.weight,LayerUnit.rows,hq,hl]

theorem all_current_release_actual {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {e:Entry}
    (he:RealEntry T s A pre e) (old:List LayerUnit) (cur:LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8)
    (hreal:∀ u∈old,u.real) (hcur:cur.real)
    {qs:List Raw} {u:State} {c:Int}
    (g:RawTrace e.state qs u c) (hqs:qs.map Raw.r=cur.rows)
    {r:Layer} {p:Pick} {rest:List Layer} {d:Int}
    (step:LegalAF r u p (greedy r u p)) (post:Run (out r u p (greedy r u p)) rest d)
    (hc:1≤r.canStop) (ht:r.terminal=false)
    (rowsEq:rows T s A=pre++qs.map Raw.r++r::rest)
    (opt:AFGlobal.PhysicalOpt T s A B)
    (bound:e.cost+c+(fee r p (greedy r u p):Int)+cut (out r u p (greedy r u p))+d+T.dep s≤B)
    (high:8*(1+(layerWeight old+cur.weight:Int))<AFShort.stock e.state):
    ∀ q∈qs,q.p.y=1+q.p.stop:=by
  have whole:=AFShort.rawTrace_append_run g (Run.cons step post)
  have hrows:rows T s A=pre++(qs.map Raw.r++r::rest):=by simpa [List.append_assoc] using rowsEq
  obtain ⟨nb,hs,hbb⟩:=physical_from_real_entry vs ns va ha hrows he whole
  have hmin:=opt nb hs
  change (nb:Int)≤e.cost+(c+((fee r p (greedy r u p):Int)+cut (out r u p (greedy r u p))+d))+T.dep s at hbb
  have eqB:(B:Int)=e.cost+c+(fee r p (greedy r u p):Int)+cut (out r u p (greedy r u p))+d+T.dep s:=by omega
  obtain ⟨entry,P,ps,k,off,hp,htrace,hcost⟩:=he
  rw [hpre] at hp
  obtain ⟨preRaw,oldRaw,heq,hpr,hor⟩:=map_raw_split hp
  rw [heq] at htrace
  obtain ⟨v,a,b,hleft,hmid,hk⟩:=AFSelection.Actual.raw_split htrace
  obtain ⟨oldUnits,hunit,hlen,hweight,hru⟩:=actual_unit_split old oldRaw hor hreal
  obtain ⟨curUnit,hcrows,hcr,hw⟩:=actual_one_unit cur qs hqs hcur
  have hreal':∀ U∈oldUnits++[curUnit],U.real:=by
    intro U hu
    rcases List.mem_append.mp hu with hh|hh
    · exact hru _ hh
    · have he:=List.mem_singleton.mp hh;subst U;exact hcr
  have high':8*(1+(AFUnit.allWeight (oldUnits++[curUnit]):Int))<AFShort.stock e.state:=by
    rw [AFUnit.weight_snoc,hweight,hw]
    exact high
  have trFull:=AFShort.rawTrace_append_run htrace whole
  have hnon:=AFSaturation.run_cost_nonneg trFull
  change 0≤k+(c+((fee r p (greedy r u p):Int)+cut (out r u p (greedy r u p))+d)) at hnon
  let f:Nat:=(a+b+c+(fee r p (greedy r u p):Int)+cut (out r u p (greedy r u p))+d).toNat
  have hf:(f:Int)=a+b+c+(fee r p (greedy r u p):Int)+cut (out r u p (greedy r u p))+d:=by dsimp [f];omega
  have hopt:AFGlobal.PhysicalOpt T s A (P+f+T.dep s):=by
    have he:B=P+f+T.dep s:=by omega
    rwa [←he]
  have hrr:rows T s A=preRaw.map Raw.r++((AFUnit.allRows oldUnits++curUnit.rows).map Raw.r++r::rest):=by
    rw [hunit,hcrows,rowsEq,hpre,←hpr,←hor]
    simp [List.map_append,List.append_assoc]
  intro q hq
  rw [←hcrows] at hq
  obtain ⟨before,after,his⟩:=List.append_of_mem hq
  rw [←hunit] at hmid
  rw [←hcrows] at g
  have hh:=AFUnit.high_unit_saturates vs ns va ha entry off oldUnits curUnit
    (by omega) hreal' his hleft hmid g high' step post hc ht rfl hrr hopt (by change a+((b+c)+(fee r p (greedy r u p):Int)+cut (out r u p (greedy r u p))+d)=(f:Int);omega)
  exact hh

theorem high_last_unit_impossible {e:State} {cur:LayerUnit} {terminal:Layer} {c:Int}
    (hc:cur.real) (ht:terminal.canStop=0)
    (g:Run e (cur.rows++[terminal]) c) (S:Nat)
    (hw:cur.weight≤S) (high:8*(1+(S:Int))<AFShort.stock e):False:=by
  have hcap:=run_stock_capacity g
  have hcur:∀ r∈cur.rows,r.canStop≤1:=by
    intro r hr
    rcases List.mem_cons.mp hr with h|h
    · rw [h,hc.1]
      omega
    · rw [(hc.2.2 r h).1]
      omega
  have sumCap:∀ xs:List Layer,(∀ r∈xs,r.canStop≤1)→(xs.map targets).sum≤2*xs.length:=by
    intro xs hx
    induction xs with
    | nil=>simp
    | cons r xs ih=>
      have h:=hx r (by simp)
      have hh:=ih (fun q hq=>hx q (by simp [hq]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [show targets r=1+r.canStop from rfl]
      omega
  have hcap':( (cur.rows++[terminal]).map targets).sum≤2*(cur.rows++[terminal]).length:=
    sumCap _ (by intro r hr;rcases List.mem_append.mp hr with h|h;exact hcur r h;have he:=List.mem_singleton.mp h;rw [he,ht];omega)
  have hlen:cur.rows.length≤cur.weight:=by unfold LayerUnit.weight;omega
  unfold AFShort.stock at high
  simp only [List.length_append,List.length_singleton] at hcap'
  omega

#print axioms actual_one_unit
#print axioms all_current_release_actual
#print axioms high_last_unit_impossible

theorem layer_rows_len (us:List LayerUnit):us.length≤(layerRows us).length:=by
  induction us with
  | nil=>simp [layerRows]
  | cons u us ih=>
    change us.length+1≤(u.rows++layerRows us).length
    simp [LayerUnit.rows]
    omega

theorem layer_station_sum (u:LayerUnit) (h:u.real):
    (u.rows.map Layer.canStop).sum=1:=by
  have zz:∀ xs:List Layer,(∀ r∈xs,r.canStop=0)→(xs.map Layer.canStop).sum=0:=by
    intro xs hx
    induction xs with
    | nil=>rfl
    | cons q qs ih=>simp [hx q (by simp),ih (fun r hr=>hx r (by simp [hr]))]
  have he:=zz u.corridor (fun r hr=>(h.2.2 r hr).1)
  simp [LayerUnit.rows,h.1,he]

theorem layer_station_sum_all (us:List LayerUnit) (h:∀ u∈us,u.real):
    ((layerRows us).map Layer.canStop).sum=us.length:=by
  have sums (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum:=by
    induction xs with
    | nil=>simp
    | cons q qs ih=>simp [ih,Nat.add_assoc]
  induction us with
  | nil=>rfl
  | cons u us ih=>
    have he:layerRows (u::us)=u.rows++layerRows us:=by rfl
    rw [he,List.map_append,sums,layer_station_sum u (h u (by simp)),ih (fun q hq=>h q (by simp [hq]))]
    simp [Nat.add_comm]

theorem stationTotal_map (qs:List Raw):
    AFSelection.Actual.stationTotal qs=((qs.map Raw.r).map Layer.canStop).sum:=by
  induction qs with
  | nil=>rfl
  | cons q qs ih=>simp [AFSelection.Actual.stationTotal,ih]

theorem window_short_geometry (cur:LayerUnit) (rest:List LayerUnit) (terminal:Layer)
    {qs:List Raw} (hr:∀ u∈cur::rest,u.real)
    (hprefix:∃ tail,cur.rows++layerRows rest++[terminal]=qs.map Raw.r++tail)
    (hlen:qs.length≤cur.rows.length+4)
    (hnon:qs.length≤(cur.rows++layerRows rest).length):
    ∃ tail,layerRows ((cur::rest).take 6)=qs.map Raw.r++tail∧AFSelection.Actual.stationTotal qs≤6:=by
  let win:=layerRows ((cur::rest).take 6)
  have hwin:win=cur.rows++layerRows (rest.take 5):=by rfl
  have hlen':(qs.map Raw.r).length≤win.length:=by
    simp only [List.length_map,hwin,List.length_append]
    by_cases h:5≤rest.length
    · have he:=layer_rows_len (rest.take 5)
      rw [List.length_take,Nat.min_eq_left h] at he
      omega
    · have he:rest.take 5=rest:=List.take_of_length_le (by omega)
      rw [he]
      simpa only [List.length_append] using hnon
  have hsplit:cur.rows++layerRows rest++[terminal]=win++(layerRows (rest.drop 5)++[terminal]):=by
    rw [hwin]
    have he:=layerRows_append (rest.take 5) (rest.drop 5)
    rw [List.take_append_drop] at he
    rw [he]
    simp [List.append_assoc]
  obtain ⟨tail,hp⟩:=hprefix
  have hp':win++(layerRows (rest.drop 5)++[terminal])=qs.map Raw.r++tail:=hsplit.symm.trans hp
  have ht:win.take (qs.map Raw.r).length=qs.map Raw.r:=by
    have he:=congrArg (List.take (qs.map Raw.r).length) hp'
    rw [List.take_append_of_le_length hlen'] at he
    have hh:List.take (qs.map Raw.r).length (qs.map Raw.r++tail)=qs.map Raw.r:=by simp
    rwa [hh] at he
  let t:=win.drop (qs.map Raw.r).length
  have he:win=qs.map Raw.r++t:=by rw [←ht];symm;exact List.take_append_drop _ _
  have sum:=layer_station_sum_all ((cur::rest).take 6) (fun u hu=>hr u (List.mem_of_mem_take hu))
  change (win.map Layer.canStop).sum=((cur::rest).take 6).length at sum
  rw [he,List.map_append] at sum
  have sums (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum:=by
    induction xs with
    | nil=>simp
    | cons q qs ih=>simp [ih,Nat.add_assoc]
  rw [sums] at sum
  have hb:((cur::rest).take 6).length≤6:=by rw [List.length_take];omega
  refine ⟨t,he,?_⟩
  rw [stationTotal_map]
  omega

#print axioms layer_rows_len
#print axioms layer_station_sum_all
#print axioms window_short_geometry

-- A bad high-stock unit row produces a true short certificate starting
-- before the unit. We keep the exact suffix after its selected zero.
-- No debt-age approximation or synthetic virtual payment is used.
theorem high_zero_to_window {e atf endState:State}
    {xs ys:List Raw} {f:Raw} {c d:Int}
    (hf:RawTrace e xs atf c) (gf:LegalAF f.r atf f.p f.x)
    (post:RawTrace (out f.r atf f.p f.x) ys endState d) (fin:Finished endState)
    (zero:0∈AFShort.debtOutputs atf (f::ys.take 4))
    (cur:LayerUnit) (rest:List LayerUnit) (terminal:Layer)
    (hr:∀ u∈cur::rest,u.real)
    (hcurrent:∃ tail:List Layer,cur.rows=xs.map Raw.r++f.r::tail)
    (rowsEq:cur.rows++layerRows rest++[terminal]=(xs++f::ys).map Raw.r)
    (S:Nat) (hS:cur.weight≤S) (high:8*(1+(S:Int))<AFShort.stock e):
    ∃ qs tail w z n,qs.map Raw.r++tail=(xs++f::ys).map Raw.r∧
      RawTrace e qs w z∧w.b=0∧AFSelection.Actual.stationTotal qs≤6∧
      (∃ rest',layerRows ((cur::rest).take 6)=qs.map Raw.r++rest')∧
      Run w tail n∧z+n=c+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+d:=by
  obtain ⟨tail0,hcur⟩:=hcurrent
  have hlen:=congrArg List.length hcur
  simp only [List.length_append,List.length_map,List.length_cons] at hlen
  have hl:xs.length≤S:=by
    have hh:cur.rows.length≤cur.weight:=by unfold LayerUnit.weight;omega
    omega
  have hpre:AFShort.stock e-2*(xs.length:Int)≤AFShort.stock atf:=(AFShort.trace_stock_bounds hf).1
  have hstep:AFShort.stock atf-2≤AFShort.stock (out f.r atf f.p f.x):=(AFShort.step_stock_bounds f.r atf f.p f.x gf).1
  have hpost:AFShort.stock (out f.r atf f.p f.x)-2*(ys.length:Int)≤AFShort.stock endState:=(AFShort.trace_stock_bounds post).1
  have he:AFShort.stock endState=0:=by obtain ⟨ha,hl,hb⟩:=fin;unfold AFShort.stock;omega
  have hOne:1≤S:=by
    have hh:1≤cur.weight:=by simp [LayerUnit.weight,LayerUnit.rows];omega
    omega
  have hys:5≤ys.length:=by omega
  let front:=ys.take 4
  let back:=ys.drop 4
  have hsplit:front++back=ys:=List.take_append_drop _ _
  have hp:RawTrace (out f.r atf f.p f.x) (front++back) endState d:=by rwa [hsplit]
  obtain ⟨mid,a,b,hfront,hback,hcost⟩:=AFSelection.Actual.raw_split hp
  have htrace:RawTrace atf (f::front) mid ((fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+a):=.cons gf hfront
  obtain ⟨u,v,w,k,l,heq,hu,hv,hzero,_,hcost2⟩:=AFShort.last_zero_split htrace (.inr zero)
  have hh:=AFShort.rawTrace_append hf hu
  have hh2:=AFShort.rawTrace_append hv hback
  have heqfull:xs++u++(v++back)=xs++f::ys:=by
    have h:=congrArg (fun q=>xs++q++back) heq
    simp only [List.append_assoc,List.cons_append] at h ⊢
    rw [hsplit] at h
    exact h.symm
  have hmap:(xs++u).map Raw.r++(v++back).map Raw.r=(xs++f::ys).map Raw.r:=by rw [←List.map_append,heqfull]
  have hbound:(xs++u).length≤cur.rows.length+4:=by
    have hlen':u.length+v.length=1+front.length:=by simpa [Nat.add_comm] using (congrArg List.length heq).symm
    have hfour:front.length≤4:=by simp [front,List.length_take];omega
    simp only [List.length_append]
    omega
  have hrowsLen:=congrArg List.length rowsEq
  simp only [List.length_append,List.length_singleton,List.length_map,List.length_cons,List.length_nil] at hrowsLen
  have hnont:(xs++u).length≤(cur.rows++layerRows rest).length:=by
    have hlen':u.length+v.length=1+front.length:=by simpa [Nat.add_comm] using (congrArg List.length heq).symm
    have hfour:front.length≤4:=by simp [front,List.length_take];omega
    simp only [List.length_append]
    omega
  have geom:=window_short_geometry cur rest terminal hr ⟨(v++back).map Raw.r,rowsEq.trans hmap.symm⟩ hbound hnont
  obtain ⟨tailw,hw,hstations⟩:=geom
  have hrun:=AFSelection.Actual.raw_to_run hh2 fin
  exact ⟨xs++u,(v++back).map Raw.r,w,c+k,l+b,hmap,hh,hzero,hstations,⟨tailw,hw⟩,hrun,by omega⟩

#print axioms high_zero_to_window
end AFHighSource
