import AFSparseReady
namespace AFReadyDispatch
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFSelection.Actual (Raw RawTrace)
open AFZeroSmall AFPrice AFPricePhysical AFMainLocal AFVirtualShort AFSourceLayout AFMain AFProgress
open AFHighDispatch AFHighClass
open AFSparse AFSparseReady AFOrdinaryPhysical AFOrdinaryComplete AFSparseSource AFPhysicalCorridor AFKernelBridge
abbrev State:=P2775Temporal.AFBridge.State
abbrev Label:=P2775Temporal.AFBridge.Label
abbrev Run:=P2775Temporal.AFBridge.Run
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

theorem replace_run {u v:Label} {tail:List Layer} {c:Int}
    (uv:Valid u.v) (vv:Valid v.v) (rep:Replace u v)
    (next:(∃ r rs,tail=r::rs∧P2775Temporal.AFBridge.Station r)∨∃ r,tail=[r]∧r.terminal=true)
    (run:Run v.v tail c):∃ d,Run u.v tail d∧u.c+d≤v.c+c:=by
  rcases rep with ⟨dom,cost⟩|⟨mu,mv,k,b,cost⟩
  · obtain ⟨d,dc,g⟩:=greedy_complete run uv dom
    exact ⟨d,greedy_sound g,by omega⟩
  · rcases next with ⟨r,rs,rfl,h⟩|⟨r,rfl,h⟩
    · obtain ⟨i,ic,g⟩:=greedy_complete run vv (by simp [Dom])
      obtain ⟨d,dc,g'⟩:=middle_replace uv mu mv k b h g
      exact ⟨d,greedy_sound g',by omega⟩
    · have term:=(AFPhysicalTerminal.terminal_exact r v.v h c).1 run
      have lock:=term.1.2.1
      have ml:=mv.2
      omega

theorem two_stage_suffix {v':Label} {z:Label} {w:State} {tail:List Layer} {c:Int}
    (zv:Valid z.v) (vv:Valid v'.v) (dom:Dom v'.v w) (rep:Replace z v')
    (next:(∃ r rs,tail=r::rs∧P2775Temporal.AFBridge.Station r)∨∃ r,tail=[r]∧r.terminal=true)
    (run:Run w tail c):∃ d,Run z.v tail d∧z.c+d≤v'.c+c:=by
  obtain ⟨d,dc,g⟩:=greedy_complete run vv dom
  obtain ⟨e,er,ec⟩:=replace_run zv vv rep next (greedy_sound g)
  exact ⟨e,er,by omega⟩

theorem two_stage_short {v':Label} {z:Label} {old w:State} {qs:List Raw} {c d:Int} {tail:List Layer}
    (zv:Valid z.v) (vv:Valid v'.v) (dom:Dom v'.v old) (rep:Replace z v')
    (front:RawTrace old qs w c) (zero:w.b=0) (run:Run w tail d)
    (nonempty:qs≠[]) (station:∀ q rest,qs=q::rest→P2775Temporal.AFBridge.Station q.r):
    ∃ ps u a b,ps.map Raw.r=qs.map Raw.r∧RawTrace z.v ps u a∧u.b=0∧Run u tail b∧z.c+a+b≤v'.c+c+d:=by
  obtain ⟨ps,u,a,rows,tr,hz,_,ud,ac⟩:=trace_dom_zero front vv dom zero
  cases ps with
  | nil=>
    have eq:qs=[]:=by simpa using rows.symm
    contradiction
  | cons p ps=>
    have sta:P2775Temporal.AFBridge.Station p.r:=by
      cases qs with
      | nil=>simp at rows
      | cons q qs=>
        have e:p.r=q.r:=(List.cons.inj rows).1
        rw [e]
        exact station q qs rfl
    obtain ⟨as',v,b,he,ht,hzero,hd,hcost⟩:=replace_short_cover zv vv rep sta tr hz
    have vd:=dom_trans hd ud
    have valid:=raw_valid ht zv
    obtain ⟨k,kle,g⟩:=greedy_complete run valid vd
    exact ⟨as',v,b,k,he.trans rows,ht,hzero,greedy_sound g,by omega⟩

theorem sat_plain_avail {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (ord:∀ r∈xs.map Prod.fst,Ordinary r) (hv:Valid t):
    (xs.length:Int)≤t.a:=by
  induction h with
  | nil=>simpa using hv.1
  | @cons t r p xs u n g tail ih=>
    have o:=ord r (by simp)
    have hp:p.stop=0:=by have :=g.legal.parking;have:=o.1;omega
    have av:=ih (fun r rm=>ord r (by simp [rm])) (out_valid g.legal)
    have spend:=g.spend
    have pos:=g.positive
    have bal:balance r t p (greedy r t p)≤0:=by change 0<max 0 (-balance r t p (greedy r t p)) at pos;omega
    change (xs.length:Int)≤(P2775Temporal.AFBridge.out r t p (greedy r t p)).a at av
    unfold P2775Temporal.AFBridge.out at av
    simp [hp,Int.max_eq_left (by omega: -0≤-(balance r t p (greedy r t p)))] at av
    simp only [hp,Int.natCast_zero,Int.add_zero] at spend
    have neg:max 0 (balance r t p (greedy r t p))=0:=Int.max_eq_left bal
    rw [neg] at av
    simp
    omega

theorem sat_raw {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c):
    ∃ qs,qs.map Raw.r=xs.map Prod.fst∧RawTrace t qs u c∧AFShort.allGreedy t qs:=by
  induction h with
  | nil=>exact ⟨[],rfl,.nil _,by simp [AFShort.allGreedy]⟩
  | @cons t r p xs u n g tail ih=>
    obtain ⟨qs,he,tr,gr⟩:=ih
    let q:Raw:=⟨r,p,greedy r t p⟩
    exact ⟨q::qs,by simp [q,he],.cons g.legal tr,⟨rfl,gr⟩⟩

#print axioms replace_run
#print axioms two_stage_suffix
#print axioms two_stage_short
#print axioms sat_plain_avail
#print axioms sat_raw

structure UnitInputs (cur:LayerUnit) (rest:List LayerUnit) (terminal:Layer)
    (fs:List Label) (n P:Nat) (R:Int):Prop where
  all:inputCap n P fs
  real:∀ u∈cur::rest,u.real
  midHcap:midH cur.corridor (layerRows rest++[terminal])≤n
  midTcap:midT cur.corridor (layerRows rest++[terminal])≤n
  endHcap:endH (layerRows rest++[terminal])≤n
  endTcap:endT (layerRows rest++[terminal])≤n
  terminalTrue:terminal.terminal=true
  kernel:StationKernels cur.station fs (midH cur.corridor (layerRows rest++[terminal])) (midT cur.corridor (layerRows rest++[terminal])) R
  corrKernel:∀ q∈actualRuns (releaseCurves (stationDo cur.station fs (midH cur.corridor (layerRows rest++[terminal])) (midT cur.corridor (layerRows rest++[terminal])) R)
      cur.corridor.length (H cur.corridor) (endH (layerRows rest++[terminal])) (endT (layerRows rest++[terminal])) (chainFee cur.corridor)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release (endH (layerRows rest++[terminal])) (endT (layerRows rest++[terminal])) cur.corridor.length q)

def unitDo (cur:LayerUnit) (rest:List LayerUnit) (terminal:Layer) (fs:List Label) (R:Int):List Label:=
  ordinaryDo cur.station cur.corridor (layerRows rest++[terminal]) fs R

theorem unit_sta {u:LayerUnit} (h:u.real):P2775Temporal.AFBridge.Station u.station:=by
  exact ⟨by rw [h.1];omega,h.2.1⟩
theorem unit_ord {u:LayerUnit} (h:u.real):∀ r∈u.corridor,Ordinary r:=by
  intro r rm
  have hh:=h.2.2 r rm
  exact ⟨hh.1,hh.2.2,hh.2.1⟩
theorem unit_next {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R):
    (∃ r rs,layerRows rest++[terminal]=r::rs∧P2775Temporal.AFBridge.Station r)∨
    ∃ r,layerRows rest++[terminal]=[r]∧r.terminal=true:=by
  cases rest with
  | nil=>exact .inr ⟨terminal,rfl,ctx.terminalTrue⟩
  | cons x xs=>
    exact .inl ⟨x.station,x.corridor++layerRows xs++[terminal],by simp [layerRows,LayerUnit.rows,List.append_assoc],unit_sta (ctx.real x (by simp))⟩

theorem unit_valid {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R):
    ∀ w∈unitDo cur rest terminal fs R,Valid w.v:=by
  let ts:=stationDo cur.station fs (midH cur.corridor (layerRows rest++[terminal])) (midT cur.corridor (layerRows rest++[terminal])) R
  have hh:0≤(cur.station.realHole.toNat:Int)∧(cur.station.realHole.toNat:Int)≤1:=by cases cur.station.realHole<;>decide
  have st:=station_after_cap fs cur.station.realHole.toNat cur.station.side.length
    (midH cur.corridor (layerRows rest++[terminal])) (midT cur.corridor (layerRows rest++[terminal])) n P
    (prefixFee cur.station) (actual (prefixFee cur.station) R) ctx.all hh ctx.midTcap ctx.midHcap
  intro w wm
  unfold unitDo ordinaryDo at wm
  split at wm
  · exact st.2.1 w wm
  · exact (corridor_after_valid ts cur.corridor.length (H cur.corridor) (endH (layerRows rest++[terminal])) (endT (layerRows rest++[terminal]))
      n (P+cur.station.side.length+3) (chainFee cur.corridor) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R)
      st.2 (H_len _) ctx.endTcap ctx.endHcap).2 w wm |>.1

theorem unit_trace_replace {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R) {v:Label} (hv:v∈fs)
    {qs:List Raw} {w:State} {a b:Int}
    (tr:RawTrace v.v qs w a) (gr:AFShort.allGreedy v.v qs) (rows:qs.map Raw.r=cur.rows)
    (post:Run w (layerRows rest++[terminal]) b):
    ∃ z∈unitDo cur rest terminal fs R,∃ v',
      Valid v'.v∧Dom v'.v w∧Replace z v'∧key z.v=key v'.v∧z.v.b=v'.v.b∧v'.c≤v.c+a∧
      (∀ q r,qs=q::r→(cur.corridor.length:Int)≤(out q.r v.v q.p q.x).a→key z.v=key w∧z.v.b=w.b):=by
  cases qs with
  | nil=>simp [LayerUnit.rows] at rows
  | cons q qs=>
    have e:q.r=cur.station:=(List.cons.inj rows).1
    have eq:qs.map Raw.r=cur.corridor:=(List.cons.inj rows).2
    cases tr with
    | @cons _ _ _ _ x legal restTr=>
      have hx:q.x=greedy q.r v.v q.p:=gr.1
      obtain ⟨z,zm,v',vv,dom,rep,k,b,cost,extra⟩:=ordinary_trace_cover cur.station cur.corridor
        (layerRows rest++[terminal]) fs n P R ctx.all (unit_sta (ctx.real cur (by simp))) ctx.midHcap ctx.midTcap ctx.endHcap ctx.endTcap
        ctx.kernel ctx.corrKernel (unit_ord (ctx.real cur (by simp))) hv e eq legal hx
        (u:=out q.r v.v q.p q.x) rfl (a:=((fee q.r q.p q.x:Int)+cut (out q.r v.v q.p q.x))) rfl restTr gr.2 post
      refine ⟨z,zm,v',vv,dom,rep,k,b,?_,?_⟩
      · change _≤v.c+((fee q.r q.p q.x:Int)+cut (out q.r v.v q.p q.x)+x)
        omega
      · intro q' qs' h ha
        have qe:=List.cons.inj h
        rw [←qe.1] at ha
        exact extra ha

theorem unit_trace_good {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R) {v:Label} (hv:v∈fs)
    {qs:List Raw} {w:State} {a b:Int}
    (tr:RawTrace v.v qs w a) (gr:AFShort.allGreedy v.v qs) (rows:qs.map Raw.r=cur.rows)
    (post:Run w (layerRows rest++[terminal]) b):
    ∃ z∈unitDo cur rest terminal fs R,∃ c,Run z.v (layerRows rest++[terminal]) c∧z.c+c≤v.c+a+b∧
      key z.v≤key w∧z.v.b≤w.b ∧
      (∀ q r,qs=q::r→(cur.corridor.length:Int)≤(out q.r v.v q.p q.x).a→key z.v=key w∧z.v.b=w.b):=by
  obtain ⟨z,zm,v',vv,dom,rep,k,b',cost,extra⟩:=unit_trace_replace ctx hv tr gr rows post
  obtain ⟨c,run,fc⟩:=two_stage_suffix (unit_valid ctx z zm) vv dom rep (unit_next ctx) post
  exact ⟨z,zm,c,run,by omega,by rw [k];exact net_key_mono dom,by rw [b'];exact dom.1,extra⟩

theorem unit_saturated_good {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R) {v:Label} (hv:v∈fs)
    {x:State} {xs:List (Layer×Pick)} {a b:Int}
    (tr:AFFixed.SatRun v.v xs x a) (rows:xs.map Prod.fst=cur.rows)
    (post:Run x (layerRows rest++[terminal]) b):
    ∃ z∈unitDo cur rest terminal fs R,∃ c,Run z.v (layerRows rest++[terminal]) c∧z.c+c≤v.c+a+b∧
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
    obtain ⟨z,zm,c,run,hcost,_,_,extra⟩:=unit_trace_good ctx hv raw all rr post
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
#print axioms unit_valid
#print axioms unit_trace_replace
#print axioms unit_trace_good
#print axioms unit_saturated_good

theorem prefix_split_len {α:Type} {a b c d:List α} (eq:a++b=c++d) (h:c.length≤a.length):
    ∃ rest,a=c++rest∧rest++b=d:=by
  have ht:=congrArg (List.take c.length) eq
  rw [List.take_append_of_le_length h,List.take_append_of_le_length (Nat.le_refl _),List.take_length] at ht
  let rest:=a.drop c.length
  have es:a=c++rest:=by rw [←ht];exact (List.take_append_drop ..).symm
  refine ⟨rest,es,?_⟩
  rw [es,List.append_assoc] at eq
  exact List.append_cancel_left eq

theorem unit_short_late {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R) {v:Label} (hv:v∈fs)
    {raw:List Raw} {w:State} {c d:Int} {tail:List Layer}
    (rows:raw.map Raw.r++tail=cur.rows++layerRows rest++[terminal])
    (tr:RawTrace v.v raw w c) (zero:w.b=0) (post:Run w tail d)
    (win:∃ suffix,layerRows ((cur::rest).take 6)=raw.map Raw.r++suffix)
    (len:cur.rows.length≤raw.length):
    ∃ z∈unitDo cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+c+d∧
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
  obtain ⟨z,zm,v',vvalid,vd,rep,zk,zb,vc,_⟩:=unit_trace_replace ctx hv preTr greedy.1 hr later
  have zv:=unit_valid ctx z zm
  cases back with
  | nil=>
    cases backTr
    have tailEq:tail=layerRows rest++[terminal]:=by simp at br;simpa [br] using lastRows
    have post'' : Run w' (layerRows rest++[terminal]) d':=by simpa [tailEq] using (greedy_sound post')
    obtain ⟨e,run,ec⟩:=two_stage_suffix zv vvalid vd rep (unit_next ctx) post''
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
#print axioms prefix_split_len
#print axioms unit_short_late

theorem greedy_append {t u:State} {qs ps:List Raw} {c:Int}
    (tr:RawTrace t qs u c) (g:AFShort.allGreedy t qs) (h:AFShort.allGreedy u ps):
    AFShort.allGreedy t (qs++ps):=by
  induction tr with
  | nil t=>exact h
  | cons l tail ih=>exact ⟨g.1,ih g.2 h⟩

theorem zero_prefix_outputs {t u:State} {qs:List Raw} {c:Int}
    (tr:RawTrace t qs u c) (zero:u.b=0):
    ∀ ps, t.b=0∨0∈AFShort.debtOutputs t (qs++ps):=by
  induction tr with
  | nil t=>exact fun _=>.inl zero
  | @cons t q qs u n l tail ih=>
    intro ps
    have g:=ih zero ps
    right
    simp only [List.cons_append,AFShort.debtOutputs,List.mem_cons]
    rcases g with h|h
    · exact .inl h.symm
    · exact .inr h

theorem unit_short_early_witness {v:Label} (vv:Valid v.v) {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer}
    {raw:List Raw} {w:State} {c d:Int} {tail:List Layer}
    (rows:raw.map Raw.r++tail=cur.rows++layerRows rest++[terminal])
    (tr:RawTrace v.v raw w c) (zero:w.b=0) (post:Run w tail d)
    (len:raw.length≤cur.rows.length):
    ∃ qs ps u endpoint a b,
      qs.map Raw.r=cur.rows∧ps.map Raw.r=layerRows rest++[terminal]∧
      RawTrace v.v qs u a∧AFShort.allGreedy v.v qs∧RawTrace u ps endpoint b∧Finished endpoint∧
      (v.v.b=0∨0∈AFShort.debtOutputs v.v qs)∧a+b≤c+d:=by
  obtain ⟨raw',w',c',eq,tr',zero',gr,dom,cc⟩:=trace_dom_zero tr vv (by simp [Dom]) zero
  have valid:=raw_valid tr' vv
  obtain ⟨d',dc,post'⟩:=greedy_complete post valid dom
  have hrows:cur.rows++(layerRows rest++[terminal])=raw'.map Raw.r++tail:=by rw [eq];simpa [List.append_assoc] using rows.symm
  have hlen:(raw'.map Raw.r).length≤cur.rows.length:=by rw [eq];simp;exact len
  obtain ⟨extra,curEq,tailEq⟩:=prefix_split_len hrows hlen
  obtain ⟨ps,U,hps,ptr,pg,fin⟩:=AFShort.raw_greedy_witness post'
  rw [←tailEq] at hps
  obtain ⟨more,after,he,hm,ha⟩:=map_raw_split hps
  rw [he] at ptr pg
  obtain ⟨u,a,b,mt,at',hc⟩:=AFSelection.Actual.raw_split ptr
  have gsplit:=AFShort.greedy_trace_split mt pg
  have full:=AFShort.rawTrace_append tr' mt
  have grfull:=greedy_append tr' gr gsplit.1
  have hq:(raw'++more).map Raw.r=cur.rows:=by rw [List.map_append,hm,←curEq]
  exact ⟨raw'++more,after,u,U,c'+a,b,hq,ha,full,grfull,at',fin,zero_prefix_outputs tr' zero' more,by omega⟩

theorem unit_short_early_high {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer}
    {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows rest++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B)
    {raw:List Raw} {w:State} {c d:Int} {tail:List Layer}
    (rows:raw.map Raw.r++tail=cur.rows++layerRows rest++[terminal])
    (tr:RawTrace v.v raw w c) (zero:w.b=0) (post:Run w tail d)
    (len:raw.length≤cur.rows.length) (bound:v.c+c+d+T.dep s≤B)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v):
    ∃ z∈unitDo cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+c+d∧z.v.b≤8:=by
  obtain ⟨qs,ps,u,endpoint,a,b,qrows,prows,qt,qgr,pt,fin,zero',fc⟩:=
    unit_short_early_witness (ctx.all.1 v hv) rows tr zero post len
  have hrows: P2775Temporal.Scan.rows T s A=pre++(qs++ps).map Raw.r:=by
    rw [List.map_append,qrows,prows,rowsAll]
    simp [List.append_assoc]
  have ub:=high_unit_zero_exit vs ns va ha he old cur hpre hold hreal (ctx.real cur (by simp)) qt qgr qrows pt fin hrows opt (by change v.c+a+b+T.dep s≤B;omega) high zero'
  have ppost:Run u (layerRows rest++[terminal]) b:=by rw [←prows];exact AFSelection.Actual.raw_to_run pt fin
  obtain ⟨z,zm,e,run,cost,_,debt,_⟩:=unit_trace_good ctx hv qt qgr qrows ppost
  exact ⟨z,zm,e,run,by omega,by omega⟩
#print axioms greedy_append
#print axioms zero_prefix_outputs
#print axioms unit_short_early_witness
#print axioms unit_short_early_high

-- Genuine six-window ordinary progress, either endpoint low debt or a new
-- certificate of exactly the same physical zero endpoint in the shifted window.
theorem unit_short_high {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer}
    {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows rest++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B) {cost:Int}
    (short:UnitShort v.v cur rest terminal cost)
    (bound:v.c+cost+T.dep s≤B)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v):
    ∃ z∈unitDo cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+cost∧
      (z.v.b≤32∨∃ nxt more,rest=nxt::more∧UnitShort z.v nxt more terminal e):=by
  obtain ⟨raw,tail,w,c,d,rows,tr,zero,_,win,post,hcost⟩:=short
  by_cases len:cur.rows.length≤raw.length
  · obtain ⟨z,zm,e,run,ec,low⟩:=unit_short_late ctx hv rows tr zero post win len
    refine ⟨z,zm,e,run,by omega,?_⟩
    rcases low with h|h
    · exact .inl (by omega)
    · exact .inr h
  · obtain ⟨z,zm,e,run,ec,debt⟩:=unit_short_early_high vs ns va ha ctx hv he old hpre hold hreal rowsAll opt rows tr zero post (by omega) (by omega) high
    exact ⟨z,zm,e,run,by omega,.inl (by omega)⟩

theorem unit_small_stock {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R) {v:Label} (hv:v∈fs)
    {T c:Int} (small:key v.v≤T) (run:GreedyRun v.v (cur.rows++layerRows rest++[terminal]) c):
    ∃ z∈unitDo cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+c∧
      key z.v≤T+3*cur.weight:=by
  obtain ⟨qs,u,qr,tr,gr,fin⟩:=AFShort.raw_greedy_witness run
  have eq:qs.map Raw.r=cur.rows++(layerRows rest++[terminal]):=by simpa [List.append_assoc] using qr
  obtain ⟨pre,later,he,hpr,hl⟩:=map_raw_split eq
  rw [he] at tr gr
  obtain ⟨w,a,b,pt,lt,cost⟩:=AFSelection.Actual.raw_split tr
  have greedy:=AFShort.greedy_trace_split pt gr
  have up:=small_stock_growth pt hpr (ctx.real cur (by simp)) small
  have post:Run w (layerRows rest++[terminal]) b:=by rw [←hl];exact AFSelection.Actual.raw_to_run lt fin
  obtain ⟨z,zm,e,run',ec,k,_,_⟩:=unit_trace_good ctx hv pt greedy.1 hpr post
  change key w≤T+3*cur.weight at up
  exact ⟨z,zm,e,run',by omega,by omega⟩

theorem unit_high_low_debt {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer}
    {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows rest++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B) {cost:Int}
    (run:GreedyRun v.v (cur.rows++layerRows rest++[terminal]) cost)
    (bound:v.c+cost+T.dep s≤B) (low:v.v.b≤32) (hterm:terminal.canStop=0)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v):
    ∃ z∈unitDo cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+cost∧
      (z.v.b≤32∨∃ nxt more,rest=nxt::more∧UnitShort z.v nxt more terminal e):=by
  rcases classify_high_unit vs ns va ha he old cur rest terminal hpre hold hreal ctx.real hterm run rowsAll opt bound high with sat|short
  · obtain ⟨xs,w,a,b,xrows,tr,post,hcost⟩:=sat
    obtain ⟨z,zm,e,run,ec,_,_,debt⟩:=unit_saturated_good ctx hv tr xrows post
    exact ⟨z,zm,e,run,by omega,.inl (by omega)⟩
  · exact unit_short_high vs ns va ha ctx hv he old hpre hold hreal rowsAll opt short bound high

theorem unit_high_singleton {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer}
    {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur rest terminal fs n P R) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows rest++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B) {cost:Int}
    (run:GreedyRun v.v (cur.rows++layerRows rest++[terminal]) cost)
    (bound:v.c+cost+T.dep s≤B) (hterm:terminal.canStop=0)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v):
    ∃ z∈unitDo cur rest terminal fs R,∃ e,Run z.v (layerRows rest++[terminal]) e∧z.c+e≤v.c+cost∧
      (key z.v=key v.v∨z.v.b≤32∨∃ nxt more,rest=nxt::more∧UnitShort z.v nxt more terminal e):=by
  rcases classify_high_unit vs ns va ha he old cur rest terminal hpre hold hreal ctx.real hterm run rowsAll opt bound high with sat|short
  · obtain ⟨xs,w,a,b,xrows,tr,post,hcost⟩:=sat
    obtain ⟨z,zm,e,run,ec,k,_,debt⟩:=unit_saturated_good ctx hv tr xrows post
    exact ⟨z,zm,e,run,by omega,.inl k⟩
  · obtain ⟨z,zm,e,run,ec,rep⟩:=unit_short_high vs ns va ha ctx hv he old hpre hold hreal rowsAll opt short bound high
    exact ⟨z,zm,e,run,ec,.inr rep⟩
#print axioms unit_short_high
#print axioms unit_small_stock
#print axioms unit_high_low_debt
#print axioms unit_high_singleton

theorem unit_saturated_next_short {cur nxt:LayerUnit} {more:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R:Int}
    (ctx:UnitInputs cur (nxt::more) terminal fs n P R) {v:Label} (hv:v∈fs)
    {x:State} {xs:List (Layer×Pick)} {a b:Int}
    (tr:AFFixed.SatRun v.v xs x a) (rows:xs.map Prod.fst=cur.rows)
    (pos:0<x.b) (short:UnitShort x nxt more terminal b):
    ∃ z∈unitDo cur (nxt::more) terminal fs R,∃ c,Run z.v (layerRows (nxt::more)++[terminal]) c∧z.c+c≤v.c+a+b∧
      UnitShort z.v nxt more terminal c:=by
  obtain ⟨sr,tail,w,d,e,srows,st,zero,cnt,win,post,bcost⟩:=short
  have hpost:=AFShort.rawTrace_append_run st post
  have hp:Run x (layerRows (nxt::more)++[terminal]) b:=by
    rw [srows,bcost] at hpost
    exact hpost
  obtain ⟨raw,rrows,rt,gr⟩:=sat_raw tr
  rw [rows] at rrows
  obtain ⟨z,zm,v',vv,dom,rep,_,_,vc,_⟩:=unit_trace_replace ctx hv rt gr rrows hp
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
  obtain ⟨ps,u,f,g,eq,ptr,pzero,prun,pc⟩:=two_stage_short (unit_valid ctx z zm) vv dom rep st zero post non starts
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
    (ctx:UnitInputs cur (nxt::more) terminal fs n P R) {v:Label} (hv:v∈fs)
    (he:RealEntry T s A pre (asEntry v)) (old nextOld:List LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real)
    (nextPre:pre++cur.rows=nextEarlier++layerRows nextOld) (nextLen:nextOld.length=8) (nextReal:∀ u∈nextOld,u.real)
    (rowsAll:rows T s A=pre++(cur.rows++layerRows (nxt::more)++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B) {cost:Int}
    (run:GreedyRun v.v (cur.rows++layerRows (nxt::more)++[terminal]) cost)
    (bound:v.c+cost+T.dep s≤B) (hterm:terminal.canStop=0)
    (high:8*(1+(layerWeight old+cur.weight:Int))<key v.v)
    (nextHigh:8*(1+(layerWeight nextOld+nxt.weight:Int))<key v.v) (sa:v.v.a<2):
    ∃ z∈unitDo cur (nxt::more) terminal fs R,∃ e,Run z.v (layerRows (nxt::more)++[terminal]) e∧z.c+e≤v.c+cost∧
      (z.v.b≤32∨UnitShort z.v nxt more terminal e):=by
  rcases classify_high_unit vs ns va ha he old cur (nxt::more) terminal hpre hold hreal ctx.real hterm run rowsAll opt bound high with sat|short
  · obtain ⟨xs,w,a,b,xrows,tr,post,hcost,ha0,_⟩:=saturated_small_a sat sa
    by_cases low:w.b≤32
    · obtain ⟨z,zm,e,run,ec,_,kb,_⟩:=unit_saturated_good ctx hv tr xrows post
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
      · obtain ⟨z,zm,e,run,ec,nextSh⟩:=unit_saturated_next_short ctx hv tr xrows (by omega) shortW
        exact ⟨z,zm,e,run,by omega,.inr nextSh⟩
  · obtain ⟨z,zm,e,run,ec,rep⟩:=unit_short_high vs ns va ha ctx hv he old hpre hold hreal rowsAll opt short bound high
    refine ⟨z,zm,e,run,ec,?_⟩
    rcases rep with low|⟨nxt',more',eq,sh⟩
    · exact .inl low
    · have heq:=List.cons.inj eq
      rw [←heq.1,←heq.2] at sh
      exact .inr sh

#print axioms unit_saturated_next_short
#print axioms unit_high_small_a_next
end AFReadyDispatch
