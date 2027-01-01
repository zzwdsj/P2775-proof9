import AFParamUnitSource
namespace AFParamBranches
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFSelection.Actual (Raw RawTrace)
open AFZeroSmall AFPrice AFPricePhysical AFMainLocal AFVirtualShort AFSourceLayout AFMain AFProgress
open AFHighDispatch AFHighClass
open AFSparse AFSparseReady AFOrdinaryPhysical AFOrdinaryComplete AFSparseSource AFPhysicalCorridor AFKernelBridge
open AFReadyDispatch
abbrev State:=P2775Temporal.AFBridge.State
abbrev Label:=P2775Temporal.AFBridge.Label
abbrev Run:=P2775Temporal.AFBridge.Run
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

theorem unit_trace_good {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R limit:Int}
    (ctx:AFParamDispatch.UnitInputs cur rest terminal fs n P R limit) {v:Label} (hv:v∈fs)
    {qs:List Raw} {w:State} {a b:Int}
    (tr:RawTrace v.v qs w a) (gr:AFShort.allGreedy v.v qs) (rows:qs.map Raw.r=cur.rows)
    (post:Run w (layerRows rest++[terminal]) b) (bound:v.c+a+b≤limit):
    ∃ z∈AFParamDispatch.unitDo n cur rest terminal fs R,∃ c,Run z.v (layerRows rest++[terminal]) c∧z.c+c≤v.c+a+b∧
      key z.v≤key w∧z.v.b≤w.b ∧
      (∀ q r,qs=q::r→(cur.corridor.length:Int)≤(out q.r v.v q.p q.x).a→key z.v=key w∧z.v.b=w.b):=by
  obtain ⟨z,zm,v',vv,dom,rep,k,b',cost,extra⟩:=AFParamDispatch.unit_trace_replace ctx hv tr gr rows post bound
  obtain ⟨c,run,fc⟩:=two_stage_suffix (AFParamDispatch.unit_valid ctx z zm) vv dom rep (AFParamDispatch.unit_next ctx) post
  exact ⟨z,zm,c,run,by omega,by rw [k];exact net_key_mono dom,by rw [b'];exact dom.1,extra⟩

theorem unit_saturated_good {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R limit:Int}
    (ctx:AFParamDispatch.UnitInputs cur rest terminal fs n P R limit) {v:Label} (hv:v∈fs)
    {x:State} {xs:List (Layer×Pick)} {a b:Int}
    (tr:AFFixed.SatRun v.v xs x a) (rows:xs.map Prod.fst=cur.rows)
    (post:Run x (layerRows rest++[terminal]) b) (bound:v.c+a+b≤limit):
    ∃ z∈AFParamDispatch.unitDo n cur rest terminal fs R,∃ c,Run z.v (layerRows rest++[terminal]) c∧z.c+c≤v.c+a+b∧
      key z.v=key v.v∧z.v.b=x.b∧z.v.b≤v.v.b:=by
  have stock:AFFixed.stock x=AFFixed.stock v.v:=(AFFixed.fixed_prefix _ _ _ _ tr).1
  have debt:=sat_debt_nonincrease tr
  cases tr with
  | nil=>simp [LayerUnit.rows] at rows
  | @cons _ r p xs x n g tail=>
    have e:r=cur.station:=(List.cons.inj rows).1
    have eq:xs.map Prod.fst=cur.corridor:=(List.cons.inj rows).2
    obtain ⟨qs,hqs,ht,hg⟩:=sat_raw tail
    let q:Raw:=⟨r,p,greedy r v.v p⟩
    have raw:RawTrace v.v (q::qs) x _:=RawTrace.cons (q:=q) g.legal ht
    have all:AFShort.allGreedy v.v (q::qs):=⟨rfl,hg⟩
    have rr:(q::qs).map Raw.r=cur.rows:=by simp [q,LayerUnit.rows,e,hqs,eq]
    obtain ⟨z,zm,c,run,hcost,_,_,extra⟩:=unit_trace_good ctx hv raw all rr post (by exact bound)
    have hd:∀ r∈xs.map Prod.fst,Ordinary r:=by rw [eq];exact unit_ord (ctx.real cur (by simp))
    have ha:=sat_plain_avail tail hd (out_valid g.legal)
    have len:=congrArg List.length eq
    simp at len
    have actual:(cur.corridor.length:Int)≤(out q.r v.v q.p q.x).a:=by
      change (cur.corridor.length:Int)≤(P2775Temporal.AFBridge.out r v.v p (greedy r v.v p)).a
      rw [←len]
      exact ha
    obtain ⟨k,b'⟩:=extra q qs rfl actual
    refine ⟨z,zm,c,run,?_,?_,b',by omega⟩
    · exact hcost
    · change key z.v=key v.v
      rw [k]
      exact stock

theorem unit_short_late {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R limit:Int}
    (ctx:AFParamDispatch.UnitInputs cur rest terminal fs n P R limit) {v:Label} (hv:v∈fs)
    {raw:List Raw} {w:State} {c d:Int} {tail:List Layer}
    (rows:raw.map Raw.r++tail=cur.rows++layerRows rest++[terminal])
    (tr:RawTrace v.v raw w c) (zero:w.b=0) (post:Run w tail d)
    (win:∃ suffix,layerRows ((cur::rest).take 6)=raw.map Raw.r++suffix)
    (len:cur.rows.length≤raw.length) (bound:v.c+c+d≤limit):
    ∃ z∈AFParamDispatch.unitDo n cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+c+d∧
      (z.v.b=0∨∃ nxt more,rest=nxt::more∧UnitShort z.v nxt more terminal e):=by
  have vv:=ctx.all.1 v hv
  obtain ⟨raw',w',c',eq,tr',zero',gr,dom,cc⟩:=trace_dom_zero tr vv (by simp [Dom]) zero
  have valid:=raw_valid tr' vv
  obtain ⟨d',dc,post'⟩:=greedy_complete post valid dom
  have hrows:raw'.map Raw.r++tail=cur.rows++(layerRows rest++[terminal]):=by rw [eq];simpa [List.append_assoc] using rows
  have hlen:cur.rows.length≤(raw'.map Raw.r).length:=by rw [eq];simp;exact len
  obtain ⟨suffix,headRows,lastRows⟩:=prefix_split_len hrows hlen
  obtain ⟨pre,back,er,hr,br⟩:=map_raw_split headRows
  rw [er] at tr' gr
  obtain ⟨u,a,b,preTr,backTr,cost⟩:=AFSelection.Actual.raw_split tr'
  have greedy:=AFShort.greedy_trace_split preTr gr
  have later:=AFShort.rawTrace_append_run backTr (greedy_sound post')
  rw [br,lastRows] at later
  obtain ⟨z,zm,v',vvalid,vd,rep,zk,zb,vc,_⟩:=AFParamDispatch.unit_trace_replace ctx hv preTr greedy.1 hr later (by omega)
  have zv:=AFParamDispatch.unit_valid ctx z zm
  cases back with
  | nil=>
    cases backTr
    have tailEq:tail=layerRows rest++[terminal]:=by simp at br;simpa [br] using lastRows
    have post'' : Run w' (layerRows rest++[terminal]) d':=by simpa [tailEq] using (greedy_sound post')
    obtain ⟨e,run,ec⟩:=two_stage_suffix zv vvalid vd rep (AFParamDispatch.unit_next ctx) post''
    have dz:z.v.b=0:=by
      have b:=vd.1
      have vl:=vvalid.2.2
      omega
    exact ⟨z,zm,e,run,by omega,.inl dz⟩
  | cons q qs=>
    have wwin:∃ suffix,layerRows ((cur::rest).take 6)=raw'.map Raw.r++suffix:=by rwa [eq]
    have he:raw'.map Raw.r=cur.rows++(q::qs).map Raw.r:=by rw [headRows,br]
    obtain ⟨wrest,hshift,hcount⟩:=window_shift_prefix cur rest ctx.real he wwin
    cases rest with
    | nil=>simp [layerRows] at hshift
    | cons nxt more=>
      have qe:q.r=nxt.station:=by
        have allRows:(q::qs).map Raw.r++tail=nxt.rows++layerRows more++[terminal]:=by rw [br,lastRows];rfl
        exact (List.cons.inj allRows).1
      have st:P2775Temporal.AFBridge.Station q.r:=by rw [qe];exact unit_sta (ctx.real nxt (by simp))
      obtain ⟨ps,U,A,B,prows,ptr,pzero,pfinal,pc⟩:=two_stage_short zv vvalid vd rep backTr zero' (greedy_sound post')
        (by simp) (by intro q' rest' e;have qeq: q=q':=(List.cons.inj e).1;rw [←qeq];exact st)
      have prows':ps.map Raw.r++tail=nxt.rows++layerRows more++[terminal]:=by
        rw [prows,br,lastRows]
        rfl
      have win':∃ rem,layerRows ((nxt::more).take 6)=ps.map Raw.r++rem:=⟨wrest,by rwa [prows]⟩
      have hcount':AFSelection.Actual.stationTotal ps≤6:=by
        rw [AFHighSource.stationTotal_map,prows,←AFHighSource.stationTotal_map]
        exact hcount
      have all:=AFShort.rawTrace_append_run ptr pfinal
      rw [prows'] at all
      exact ⟨z,zm,A+B,all,by omega,.inr ⟨nxt,more,rfl,ps,tail,U,A,B,prows',ptr,pzero,hcount',win',pfinal,rfl⟩⟩

theorem unit_short_early_high {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer}
    {fs:List Label} {n P:Nat} {R:Int}
    (ctx:AFParamDispatch.UnitInputs cur rest terminal fs n P R ((B:Int)-T.dep s)) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows rest++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B)
    {raw:List Raw} {w:State} {c d:Int} {tail:List Layer}
    (rows:raw.map Raw.r++tail=cur.rows++layerRows rest++[terminal])
    (tr:RawTrace v.v raw w c) (zero:w.b=0) (post:Run w tail d)
    (len:raw.length≤cur.rows.length) (bound:v.c+c+d+T.dep s≤B)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v):
    ∃ z∈AFParamDispatch.unitDo n cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+c+d∧z.v.b≤8:=by
  obtain ⟨qs,ps,u,endpoint,a,b,qrows,prows,qt,qgr,pt,fin,zero',fc⟩:=
    unit_short_early_witness (ctx.all.1 v hv) rows tr zero post len
  have hrows: P2775Temporal.Scan.rows T s A=pre++(qs++ps).map Raw.r:=by
    rw [List.map_append,qrows,prows,rowsAll]
    simp [List.append_assoc]
  have ub:=high_unit_zero_exit vs ns va ha he old cur hpre hold hreal (ctx.real cur (by simp)) qt qgr qrows pt fin hrows opt (by change v.c+a+b+T.dep s≤B;omega) high zero'
  have ppost:Run u (layerRows rest++[terminal]) b:=by rw [←prows];exact AFSelection.Actual.raw_to_run pt fin
  obtain ⟨z,zm,e,run,cost,_,debt,_⟩:=unit_trace_good ctx hv qt qgr qrows ppost (by omega)
  exact ⟨z,zm,e,run,by omega,by omega⟩

theorem unit_short_high {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer}
    {fs:List Label} {n P:Nat} {R:Int}
    (ctx:AFParamDispatch.UnitInputs cur rest terminal fs n P R ((B:Int)-T.dep s)) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows rest++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B) {cost:Int}
    (short:UnitShort v.v cur rest terminal cost)
    (bound:v.c+cost+T.dep s≤B)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v):
    ∃ z∈AFParamDispatch.unitDo n cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+cost∧
      (z.v.b≤32∨∃ nxt more,rest=nxt::more∧UnitShort z.v nxt more terminal e):=by
  obtain ⟨raw,tail,w,c,d,rows,tr,zero,_,win,post,hcost⟩:=short
  by_cases len:cur.rows.length≤raw.length
  · obtain ⟨z,zm,e,run,ec,low⟩:=unit_short_late ctx hv rows tr zero post win len (by omega)
    refine ⟨z,zm,e,run,by omega,?_⟩
    rcases low with h|h
    · exact .inl (by omega)
    · exact .inr h
  · obtain ⟨z,zm,e,run,ec,debt⟩:=unit_short_early_high vs ns va ha ctx hv he old hpre hold hreal rowsAll opt rows tr zero post (by omega) (by omega) high
    exact ⟨z,zm,e,run,by omega,.inl (by omega)⟩

theorem unit_small_stock {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R limit:Int}
    (ctx:AFParamDispatch.UnitInputs cur rest terminal fs n P R limit) {v:Label} (hv:v∈fs)
    {T c:Int} (small:key v.v≤T) (run:GreedyRun v.v (cur.rows++layerRows rest++[terminal]) c) (bound:v.c+c≤limit):
    ∃ z∈AFParamDispatch.unitDo n cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+c∧
      key z.v≤T+3*cur.weight:=by
  obtain ⟨qs,u,qr,tr,gr,fin⟩:=AFShort.raw_greedy_witness run
  have eq:qs.map Raw.r=cur.rows++(layerRows rest++[terminal]):=by simpa [List.append_assoc] using qr
  obtain ⟨pre,later,he,hpr,hl⟩:=map_raw_split eq
  rw [he] at tr gr
  obtain ⟨w,a,b,pt,lt,cost⟩:=AFSelection.Actual.raw_split tr
  have greedy:=AFShort.greedy_trace_split pt gr
  have up:=small_stock_growth pt hpr (ctx.real cur (by simp)) small
  have post:Run w (layerRows rest++[terminal]) b:=by rw [←hl];exact AFSelection.Actual.raw_to_run lt fin
  obtain ⟨z,zm,e,run',ec,k,_,_⟩:=unit_trace_good ctx hv pt greedy.1 hpr post (by omega)
  change key w≤T+3*cur.weight at up
  exact ⟨z,zm,e,run',by omega,by omega⟩

theorem unit_high_low_debt {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer}
    {fs:List Label} {n P:Nat} {R:Int}
    (ctx:AFParamDispatch.UnitInputs cur rest terminal fs n P R ((B:Int)-T.dep s)) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows rest++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B) {cost:Int}
    (run:GreedyRun v.v (cur.rows++layerRows rest++[terminal]) cost)
    (bound:v.c+cost+T.dep s≤B) (low:v.v.b≤32) (hterm:terminal.canStop=0)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v):
    ∃ z∈AFParamDispatch.unitDo n cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+cost∧
      (z.v.b≤32∨∃ nxt more,rest=nxt::more∧UnitShort z.v nxt more terminal e):=by
  rcases classify_high_unit vs ns va ha he old cur rest terminal hpre hold hreal ctx.real hterm run rowsAll opt bound high with sat|short
  · obtain ⟨xs,w,a,b,xrows,tr,post,hcost⟩:=sat
    obtain ⟨z,zm,e,run,ec,_,_,debt⟩:=unit_saturated_good ctx hv tr xrows post (by omega)
    exact ⟨z,zm,e,run,by omega,.inl (by omega)⟩
  · exact unit_short_high vs ns va ha ctx hv he old hpre hold hreal rowsAll opt short bound high

theorem unit_high_singleton {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer}
    {fs:List Label} {n P:Nat} {R:Int}
    (ctx:AFParamDispatch.UnitInputs cur rest terminal fs n P R ((B:Int)-T.dep s)) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows rest++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B) {cost:Int}
    (run:GreedyRun v.v (cur.rows++layerRows rest++[terminal]) cost)
    (bound:v.c+cost+T.dep s≤B) (hterm:terminal.canStop=0)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v):
    ∃ z∈AFParamDispatch.unitDo n cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+cost∧
      (key z.v=key v.v∨z.v.b≤32∨∃ nxt more,rest=nxt::more∧UnitShort z.v nxt more terminal e):=by
  rcases classify_high_unit vs ns va ha he old cur rest terminal hpre hold hreal ctx.real hterm run rowsAll opt bound high with sat|short
  · obtain ⟨xs,w,a,b,xrows,tr,post,hcost⟩:=sat
    obtain ⟨z,zm,e,run,ec,k,_,debt⟩:=unit_saturated_good ctx hv tr xrows post (by omega)
    exact ⟨z,zm,e,run,by omega,.inl k⟩
  · obtain ⟨z,zm,e,run,ec,rep⟩:=unit_short_high vs ns va ha ctx hv he old hpre hold hreal rowsAll opt short bound high
    exact ⟨z,zm,e,run,ec,.inr rep⟩

theorem unit_saturated_next_short {cur nxt:LayerUnit} {more:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R limit:Int}
    (ctx:AFParamDispatch.UnitInputs cur (nxt::more) terminal fs n P R limit) {v:Label} (hv:v∈fs)
    {x:State} {xs:List (Layer×Pick)} {a b:Int}
    (tr:AFFixed.SatRun v.v xs x a) (rows:xs.map Prod.fst=cur.rows)
    (pos:0<x.b) (short:UnitShort x nxt more terminal b) (bound:v.c+a+b≤limit):
    ∃ z∈AFParamDispatch.unitDo n cur (nxt::more) terminal fs R,∃ c,Run z.v (layerRows (nxt::more)++[terminal]) c∧z.c+c≤v.c+a+b∧
      UnitShort z.v nxt more terminal c:=by
  obtain ⟨sr,tail,w,d,e,srows,st,zero,cnt,win,post,bcost⟩:=short
  have hpost:=AFShort.rawTrace_append_run st post
  have hp:Run x (layerRows (nxt::more)++[terminal]) b:=by
    rw [srows,bcost] at hpost
    exact hpost
  obtain ⟨raw,rrows,rt,gr⟩:=sat_raw tr
  rw [rows] at rrows
  obtain ⟨z,zm,v',vv,dom,rep,_,_,vc,_⟩:=AFParamDispatch.unit_trace_replace ctx hv rt gr rrows hp bound
  have non:sr≠[]:=by
    intro h
    subst sr
    cases st
    omega
  have starts:∀ q rest,sr=q::rest→P2775Temporal.AFBridge.Station q.r:=by
    intro q rest he
    rw [he] at srows
    have qe:q.r=nxt.station:=(List.cons.inj srows).1
    rw [qe]
    exact unit_sta (ctx.real nxt (by simp))
  obtain ⟨ps,u,f,g,eq,ptr,pzero,prun,pc⟩:=two_stage_short (AFParamDispatch.unit_valid ctx z zm) vv dom rep st zero post non starts
  have psrows:ps.map Raw.r++tail=nxt.rows++layerRows more++[terminal]:=by rw [eq];exact srows
  have pw:∃ suffix,layerRows ((nxt::more).take 6)=ps.map Raw.r++suffix:=by rwa [eq]
  have ls:AFSelection.Actual.stationTotal ps≤6:=by
    rw [AFHighSource.stationTotal_map,eq,←AFHighSource.stationTotal_map]
    exact cnt
  have run:=AFShort.rawTrace_append_run ptr prun
  rw [psrows] at run
  exact ⟨z,zm,f+g,run,by omega,ps,tail,u,f,g,psrows,ptr,pzero,ls,pw,prun,rfl⟩

theorem unit_high_small_a_next {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier nextEarlier:List Layer} {cur nxt:LayerUnit} {more:List LayerUnit} {terminal:Layer}
    {fs:List Label} {n P:Nat} {R:Int}
    (ctx:AFParamDispatch.UnitInputs cur (nxt::more) terminal fs n P R ((B:Int)-T.dep s)) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old nextOld:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (nextPre:pre++cur.rows=nextEarlier++layerRows nextOld) (nextLen:nextOld.length=8) (nextReal:∀ u∈nextOld,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows (nxt::more)++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B) {cost:Int}
    (run:GreedyRun v.v (cur.rows++layerRows (nxt::more)++[terminal]) cost)
    (bound:v.c+cost+T.dep s≤B) (hterm:terminal.canStop=0)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v)
    (nextHigh:8*(1+(layerWeight nextOld+nxt.weight:Int))<key v.v) (sa:v.v.a<2):
    ∃ z∈AFParamDispatch.unitDo n cur (nxt::more) terminal fs R,∃ e,Run z.v (layerRows (nxt::more)++[terminal]) e∧z.c+e≤v.c+cost∧
      (z.v.b≤32∨UnitShort z.v nxt more terminal e):=by
  rcases classify_high_unit vs ns va ha he old cur (nxt::more) terminal hpre hold hreal ctx.real hterm run rowsAll opt bound high with sat|short
  · obtain ⟨xs,w,a,b,xrows,tr,post,hcost,ha0,_⟩:=saturated_small_a sat sa
    by_cases low:w.b≤32
    · obtain ⟨z,zm,e,run,ec,_,kb,_⟩:=unit_saturated_good ctx hv tr xrows post (by omega)
      exact ⟨z,zm,e,run,by omega,.inl (by omega)⟩
    · have hr:RealEntry T s A (pre++cur.rows) ⟨w,v.c+a⟩:=by
        have e:=AFVirtualPhysical.real_entry_append_sat he tr
        rwa [xrows] at e
      have vld:Valid w:=by
        obtain ⟨raw,_,rraw,_⟩:=sat_raw tr
        exact raw_valid rraw (ctx.all.1 v hv)
      obtain ⟨g,gc,gr⟩:=greedy_complete post vld (by simp [Dom])
      have k:AFFixed.stock w=AFFixed.stock v.v:=(AFFixed.fixed_prefix _ _ _ _ tr).1
      have hhi:8*(1+(layerWeight nextOld+nxt.weight:Int))<AFShort.stock w:=by
        change key w=key v.v at k
        change _<key w
        omega
      have nrows:rows T s A=(pre++cur.rows)++(nxt.rows++layerRows more++[terminal]):=by
        rw [rowsAll]
        simp [layerRows,List.append_assoc]
      have rr:∀ u∈nxt::more,u.real:=fun u um=>ctx.real u (by simp [um])
      have bb:(⟨w,v.c+a⟩:Entry).cost+g+T.dep s≤B:=by
        change v.c+a+g+T.dep s≤B
        omega
      rcases classify_high_unit vs ns va ha hr nextOld nxt more terminal nextPre nextLen nextReal rr hterm gr nrows opt bb hhi with bad|shortW
      · exfalso
        exact zero_a_no_saturated ha0 bad
      · obtain ⟨z,zm,e,run,ec,nextSh⟩:=unit_saturated_next_short ctx hv tr xrows (by omega) shortW (by omega)
        exact ⟨z,zm,e,run,by omega,.inr nextSh⟩
  · obtain ⟨z,zm,e,run,ec,rep⟩:=unit_short_high vs ns va ha ctx hv he old hpre hold hreal rowsAll opt short bound high
    refine ⟨z,zm,e,run,ec,?_⟩
    rcases rep with low|⟨nxt',more',eq,sh⟩
    · exact .inl low
    · have heq:=List.cons.inj eq
      rw [←heq.1,←heq.2] at sh
      exact .inr sh
#print axioms unit_trace_good
#print axioms unit_saturated_good
#print axioms unit_short_late
#print axioms unit_short_early_high
#print axioms unit_short_high
#print axioms unit_small_stock
#print axioms unit_high_low_debt
#print axioms unit_high_singleton
#print axioms unit_saturated_next_short
#print axioms unit_high_small_a_next
end AFParamBranches

