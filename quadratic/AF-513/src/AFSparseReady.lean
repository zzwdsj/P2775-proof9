import AFOrdinaryComplete
import AFShortAdvance
namespace AFSparseReady
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open AFSparse AFSparseSource AFPhysicalCorridor AFOrdinaryPhysical AFOrdinaryShort AFSparseCorridor
abbrev Label:=P2775Temporal.AFBridge.Label
abbrev out:=AFSparseSource.out
abbrev cut:=AFSparseSource.cut
theorem sparse_profile_cover_eq (pref:Int→Int) (R:Int) (mode:BatchMode) (holes tasks B n:Nat)
    (xs:List CurveRecord) (cap:curveCap n xs)
    (kernel:∀ r∈actualRuns xs,RowKernel pref R r (makeBatchGroup mode holes tasks B r))
    (prof:∀ c∈xs,∀ x,inDomain mode holes tasks B c x→Profile mode c x)
    (c:CurveRecord) (hc:c∈xs) (x:Int) (hx:inDomain mode holes tasks B c x):
    ∃ w∈batchLabels mode holes tasks B xs (actual pref R) pref,
      (key w.v=key (curveSend mode pref c x).v∧w.v.b=(curveSend mode pref c x).v.b)∧
      ((Dom w.v (curveSend mode pref c x).v∧w.c≤(curveSend mode pref c x).c)∨
      (Middle w.v∧Middle (curveSend mode pref c x).v∧key w.v=key (curveSend mode pref c x).v∧
       w.v.b=(curveSend mode pref c x).v.b∧w.c+4≤(curveSend mode pref c x).c)):=by
  have single:∀ r∈actualRuns xs,∀ i j,i<groupWidth (makeBatchGroup mode holes tasks B r)→feasible r (makeBatchGroup mode holes tasks B r) i j→
      (makeBatchGroup mode holes tasks B r).tag<5→∀ b,feasible r (makeBatchGroup mode holes tasks B r) i b→(col r b).priority=(col r j).priority:=by
    intro r rm i j hi hj small b hb
    let g:=makeBatchGroup mode holes tasks B r
    have jb:∀ h,feasible r g i h→(col r h).fixed=r.first.fixed∧(col r h).tag=r.first.tag∧
        inDomain mode holes tasks B (col r h) (AFSparse.row g i):=by
      intro h hfeas
      have spec:=actual_runs_exact xs
      have cm:=col_mem r h
      have cc:=cap _ (run_item_source xs r rm _ cm)
      have fcap:=cap r.first (run_item_source xs r rm r.first (by simp [CurveRun.items]))
      have code:=spec.keys r rm _ cm
      unfold CurveRun.key CurveRecord.code at code
      have eq:(col r h).fixed=r.first.fixed∧(col r h).tag=r.first.tag:=by omega
      have gr:=same_group (mode:=mode) (holes:=holes) (tasks:=tasks) (B:=B) eq.1 eq.2
      refine ⟨eq.1,eq.2,?_⟩
      dsimp only [inDomain,groupOf] 
      change (groupOf mode holes tasks B (col r h)).low≤AFSparse.row g i∧
        AFSparse.row g i≤(groupOf mode holes tasks B (col r h)).high∧
        (groupOf mode holes tasks B (col r h)).A≤AFSparse.row g i-(col r h).shift∧
        AFSparse.row g i-(col r h).shift≤(groupOf mode holes tasks B (col r h)).B
      rw [gr.1,gr.2.1,gr.2.2.1,gr.2.2.2]
      have hh:groupHigh g≥AFSparse.row g i:=by
        change i<(groupHigh g+1-groupLow g).toNat at hi
        unfold AFSparse.row
        omega
      have hl:groupLow g≤AFSparse.row g i:=by unfold AFSparse.row;omega
      change g.low≤AFSparse.row g i∧AFSparse.row g i≤g.high∧g.A≤AFSparse.row g i-(col r h).shift∧AFSparse.row g i-(col r h).shift≤g.B
      unfold groupLow at hl
      unfold groupHigh at hh
      exact ⟨by omega,by omega,hfeas.2⟩
    obtain ⟨bf,bt,bd⟩:=jb b hb
    obtain ⟨jf,jt,jd⟩:=jb j hj
    have bc:=prof _ (run_item_source xs r rm _ (col_mem r b)) _ bd
    have jc:=prof _ (run_item_source xs r rm _ (col_mem r j)) _ jd
    rcases profile_same (pref:=pref) bc jc (bt.trans jt.symm) (bf.trans jf.symm) with same|mid
    · have eq:=congrArg (fun (v:State)=>v.a) same
      cases mode <;> simp [curveSend] at eq <;> omega
    · dsimp only [Profile] at bc
      have sb:(col r b).tag<5:=by
        change r.first.tag<5 at small
        omega
      have pr:=bc.1 sb
      rw [←profile_state (pref:=pref)] at pr
      unfold Middle at mid
      unfold categoryInt at pr
      repeat' first | omega | split at pr
  obtain ⟨w,hw,⟨d,dm,df,dt,dom,rfl⟩,⟨k,b⟩,cover⟩:=sparse_cover pref R mode holes tasks B n xs cap kernel single c hc x hx
  refine ⟨_,hw,⟨k,b⟩,?_⟩
  rcases cover with h|gap
  · exact .inl h
  · rcases profile_same (pref:=pref) (prof d dm x dom) (prof c hc x hx) dt df with eq|mid
    · exact .inl ⟨by rw [eq];exact ⟨Int.le_refl _,Int.le_refl _,rfl⟩,by omega⟩
    · exact .inr ⟨mid.1,mid.2,k,b,gap⟩
#print axioms sparse_profile_cover_eq
theorem station_sparse_raw_cover_eq (r:Layer) (fs:List Label) (holes tasks n P:Nat) (R:Int)
    (all:inputCap n P fs) (hs:P2775Temporal.AFBridge.Station r) (hn:holes≤n) (ht:tasks≤n)
    (kernels:StationKernels r fs holes tasks R)
    {v w:Label} (hv:v∈fs) (step:StepLabel r v w) (cap:OutCap w holes tasks):
    ∃ u∈stationRaw fs r.realHole.toNat r.side.length holes tasks (prefixFee r) (actual (prefixFee r) R),key u.v=key w.v∧u.v.b=w.v.b∧Replace u w:=by
  obtain ⟨p,leg,ew,ec⟩:=step
  let h:Int:=r.realHole.toNat
  let z:Int:=p.stop
  let y:Int:=p.y
  let m:Int:=p.m
  have h0:0≤h∧h≤1:=by cases e:r.realHole <;> simp [h,e]
  have pair: (z,y)∈stationPairs:=legal_pair r v.v p leg
  have hm:0≤m∧m≤r.side.length:=by have :=leg.capacity;dsimp [m];omega
  have ew':fullLabel v h z y m (prefixFee r)=w:=by
    have f:=label_full r v p leg
    change _=w
    rw [show fullLabel v h z y m (prefixFee r)=_ from f]
    change w.v=AFSparseSource.out r v.v p (greedy r v.v p) at ew
    change w.c=v.c+fee r p (greedy r v.v p)+AFSparseSource.cut w.v at ec
    rw [←ew,←ec]
  have cap':OutCap (fullLabel v h z y m (prefixFee r)) holes tasks:=by rwa [ew']
  have dc:=debt_input_facts fs h r.side.length holes tasks n P all h0 ht
  have ecap:=extra_input_facts fs h r.side.length tasks n P all h0 ht
  have dc':curveCap n (stationDebtCurves fs h r.side.length holes tasks):=fun c cm=>⟨(dc c cm).1,(dc c cm).2.1⟩
  have ec':curveCap n (stationExtraCurves fs h r.side.length tasks):=fun c cm=>⟨(ecap c cm).1,(ecap c cm).2.1⟩
  rcases full_represented v h z y m r.side.length holes tasks (prefixFee r) leg.valid h0 pair hm cap' with d|⟨c,hc,x,hx,eq⟩|⟨c,hc,x,hx,eq⟩
  · refine ⟨w,?_,rfl,rfl,.inl ⟨⟨Int.le_refl _,Int.le_refl _,rfl⟩,Int.le_refl _⟩⟩
    unfold stationRaw
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    left
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_flatMap.mpr ⟨(z,y),pair,List.mem_filterMap.mpr ⟨m,d.1,by rw [d.2,ew']⟩⟩⟩
  · have cm:c∈stationDebtCurves fs h r.side.length holes tasks:=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_filterMap.mpr ⟨(z,y),pair,hc⟩⟩
    obtain ⟨u,um,eqkb,hcov⟩:=sparse_profile_cover_eq (prefixFee r) R .debt holes tasks r.side.length n
      (stationDebtCurves fs h r.side.length holes tasks) dc' kernels.debt (debt_profiles r fs holes tasks hs all.1) c cm x hx
    have e:w=curveSend .debt (prefixFee r) c x:=ew'.symm.trans eq
    rw [←e] at hcov eqkb
    exact ⟨u,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr um))),eqkb.1,eqkb.2,hcov⟩
  · have cm:c∈stationExtraCurves fs h r.side.length tasks:=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_filterMap.mpr ⟨(z,y),pair,hc⟩⟩
    obtain ⟨u,um,eqkb,hcov⟩:=sparse_profile_cover_eq (prefixFee r) R .extra holes tasks r.side.length n
      (stationExtraCurves fs h r.side.length tasks) ec' kernels.extra (extra_profiles r fs holes tasks hs all.1) c cm x hx
    have e:w=curveSend .extra (prefixFee r) c x:=ew'.symm.trans eq
    rw [←e] at hcov eqkb
    exact ⟨u,List.mem_append.mpr (.inr um),eqkb.1,eqkb.2,hcov⟩
#print axioms station_sparse_raw_cover_eq
theorem station_sparse_dominates_eq (r:Layer) (fs:List Label) (holes tasks n P:Nat) (R:Int)
    (all:inputCap n P fs) (hs:P2775Temporal.AFBridge.Station r) (hn:holes≤n) (ht:tasks≤n)
    (kernels:StationKernels r fs holes tasks R)
    {v w:Label} (hv:v∈fs) (step:StepLabel r v w) (cap:OutCap w holes tasks):
    ∃ u∈stationAfter fs r.realHole.toNat r.side.length holes tasks (prefixFee r) (actual (prefixFee r) R),
      key u.v=key w.v∧u.v.b=w.v.b∧Dom u.v w.v∧u.c≤w.c:=by
  let raw:=stationRaw fs r.realHole.toNat r.side.length holes tasks (prefixFee r) (actual (prefixFee r) R)
  have hvalid:∀ u∈raw,Valid u.v:=by
    intro u um
    have hh:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole<;>decide
    exact (station_raw_good fs r.realHole.toNat r.side.length holes tasks n P (prefixFee r) (actual (prefixFee r) R) all hh ht hn u um).1
  have rawstep:∀ u∈raw,∃ p∈fs,StepLabel r p u:=
    station_raw_step_sound r fs holes tasks n P (actual (prefixFee r) R) all hs hn ht
  have first:∀ v∈fs,∀ w,StepLabel r v w→OutCap w holes tasks→∃ u∈raw,key u.v=key w.v∧u.v.b=w.v.b∧Replace u w:=
    fun v hv w h cap=>station_sparse_raw_cover_eq r fs holes tasks n P R all hs hn ht kernels hv h cap
  have boundary (p:Label) (hp:p∈fs) (u v:Label) (step:StepLabel r p u) (mid:Middle u.v∧Middle v.v∧key u.v=key v.v∧u.v.b=v.v.b∧u.c+4≤v.c)
      (cap:OutCap v holes tasks):∃ z∈raw,key z.v=key v.v∧z.v.b=v.v.b∧Dom z.v v.v∧z.c≤v.c∧z.v.l≤2:=by
    obtain ⟨w,sw,wl,wk,wb,wd,wc⟩:=repair_middle hs step mid
    have cap':OutCap w holes tasks:=by unfold OutCap at *;omega
    obtain ⟨z,zm,zk,zb,rep⟩:=first p hp w sw cap'
    rcases rep with ⟨dom,fee⟩|m
    · exact ⟨z,zm,zk.trans wk,zb.trans wb,dom_trans dom wd,by omega,by have :=dom.2.1;omega⟩
    · have :=m.2.1.2
      omega
  obtain ⟨u,um,uk,ub,rep⟩:=first v hv w step cap
  have exist:∃ t∈raw,key t.v=key w.v∧t.v.b=w.v.b∧Dom t.v w.v∧t.c≤w.c:=by
    rcases rep with rep|mid
    · exact ⟨u,um,uk,ub,rep⟩
    · obtain ⟨p,hp,st⟩:=rawstep u um
      obtain ⟨z,zm,zk,zb,zd,zc,_⟩:=boundary p hp u w st mid cap
      exact ⟨z,zm,zk,zb,zd,zc⟩
  obtain ⟨t,tm,tk,tb,td,tc⟩:=exist
  obtain ⟨q,qm,qk,qbetter⟩:=compress_covered tm
  rcases slot_same_or_gap (hvalid q (compress_sound qm)) (hvalid t tm) qk qbetter with ⟨dom,fee⟩|⟨mid,mid',gap⟩
  · exact ⟨q,qm,qk.1.trans tk,qk.2.1.trans tb,dom_trans dom td,by omega⟩
  · obtain ⟨p,hp,st⟩:=rawstep q (compress_sound qm)
    have capT:OutCap t holes tasks:=by
      obtain ⟨debt,lock,net⟩:=td
      unfold P2775Temporal.AFBridge.net at net
      unfold OutCap key at *
      omega
    obtain ⟨z,zm,zk,zb,zd,zc,zl⟩:=boundary p hp q t st ⟨mid,mid',qk.1,qk.2.1,gap⟩ capT
    obtain ⟨y,ym,yk,yb⟩:=compress_covered zm
    obtain ⟨yd,yc⟩:=boundary_same (hvalid y (compress_sound ym)) (hvalid z zm) yk yb zl
    exact ⟨y,ym,yk.1.trans (zk.trans tk),yk.2.1.trans (zb.trans tb),dom_trans yd (dom_trans zd td),by omega⟩
#print axioms station_sparse_dominates_eq
theorem corridor_raw_cover_eq (rs:List Layer) (fs:List Label) (holes tasks n P:Nat) (R:Int)
    (all:inputCap n P fs) (hn:holes≤n) (ht:tasks≤n)
    (kernel:∀ q∈actualRuns (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release holes tasks rs.length q))
    {v:Label} (hv:v∈fs) (y:Nat) (hy:y≤rs.length) (cap:OutCap (full rs v y) holes tasks):
    ∃ w∈corridorRaw fs rs.length (H rs) holes tasks (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R),
      key w.v=key (full rs v y).v∧w.v.b=(full rs v y).v.b∧Replace w (full rs v y):=by
  rcases full_rep rs v (all.1 v hv) holes tasks y hy cap with d|⟨c,he,x,hx,eq⟩
  · refine ⟨full rs v y,List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨v,hv,d⟩)),?_⟩
    refine ⟨rfl,rfl,?_⟩
    exact .inl ⟨⟨Int.le_refl _,Int.le_refl _,rfl⟩,Int.le_refl _⟩
  · have cm:c∈releaseCurves fs rs.length (H rs) holes tasks (chainFee rs):=List.mem_filterMap.mpr ⟨v,hv,he⟩
    have facts:=release_curves_facts fs rs.length (H rs) holes tasks n P (chainFee rs) all (H_len rs) hn ht
    have ccap:curveCap n (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)):=fun q qm=>⟨(facts q qm).1,(facts q qm).2.1⟩
    obtain ⟨w,wm,kb,rep⟩:=sparse_profile_cover_eq AFPhysicalCorridor.tri R .release holes tasks rs.length n _
      ccap kernel (release_profiles rs fs holes tasks all.1) c cm x hx
    rw [←eq] at rep kb
    exact ⟨w,List.mem_append.mpr (.inr wm),kb.1,kb.2,rep⟩

theorem same_key_dom_of_lock {u v:State} (k:key u=key v) (b:u.b=v.b) (l:u.l≤v.l):Dom u v:=by
  refine ⟨by omega,l,?_⟩
  unfold P2775Temporal.AFBridge.net
  unfold key at k
  omega

theorem replace_trans {u v w:Label} (ku:key u.v=key v.v) (bu:u.v.b=v.v.b)
    (kv:key v.v=key w.v) (bv:v.v.b=w.v.b)
    (a:Replace u v) (b:Replace v w) : Replace u w:=by
  have uk:=ku.trans kv
  have ub:=bu.trans bv
  rcases a with ⟨da,ca⟩|⟨um,vm,_,_,ca⟩
  · rcases b with ⟨db,cb⟩|⟨vm,wm,_,_,cb⟩
    · exact .inl ⟨dom_trans da db,by omega⟩
    · by_cases lock:u.v.l≤w.v.l
      · exact .inl ⟨same_key_dom_of_lock uk ub lock,by omega⟩
      · have ul:u.v.l≥3:=by have:=wm.2;omega
        have ua:u.v.a≥2:=by have :=da.2.1;have :=vm.1;unfold key at ku;omega
        exact .inr ⟨⟨ua,ul⟩,wm,uk,ub,by omega⟩
  · rcases b with ⟨db,cb⟩|⟨_,wm,_,_,cb⟩
    · by_cases lock:u.v.l≤w.v.l
      · exact .inl ⟨same_key_dom_of_lock uk ub lock,by omega⟩
      · have wl:w.v.l≥3:=by have:=vm.2;have:=db.2.1;omega
        have wa:w.v.a≥2:=by have :=um.1;unfold key at uk;omega
        exact .inr ⟨um,⟨wa,wl⟩,uk,ub,by omega⟩
    · exact .inr ⟨um,wm,uk,ub,by omega⟩

theorem corridor_after_replace (rs:List Layer) (fs:List Label) (holes tasks n P:Nat) (R:Int)
    (all:inputCap n P fs) (hn:holes≤n) (ht:tasks≤n)
    (kernel:∀ q∈actualRuns (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release holes tasks rs.length q))
    {v:Label} (hv:v∈fs) (y:Nat) (hy:y≤rs.length) (cap:OutCap (full rs v y) holes tasks):
    ∃ w∈corridorAfter fs rs.length (H rs) holes tasks (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R),
      key w.v=key (full rs v y).v∧w.v.b=(full rs v y).v.b∧Replace w (full rs v y):=by
  let raw:=corridorRaw fs rs.length (H rs) holes tasks (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R)
  have val:∀ u∈raw,Valid u.v:=fun u m=>(corridor_raw_valid fs rs.length (H rs) holes tasks n P _ _ _ all (H_len rs) ht hn u m).1
  obtain ⟨u,um,uk,ub,rep⟩:=corridor_raw_cover_eq rs fs holes tasks n P R all hn ht kernel hv y hy cap
  obtain ⟨w,wm,wk,better⟩:=compress_covered um
  have hrep:Replace w u:=by
    rcases slot_same_or_gap (val w (compress_sound wm)) (val u um) wk better with h|h
    · exact .inl h
    · exact .inr ⟨h.1,h.2.1,wk.1,wk.2.1,h.2.2⟩
  exact ⟨w,wm,wk.1.trans uk,wk.2.1.trans ub,replace_trans wk.1 wk.2.1 uk ub hrep rep⟩
#print axioms corridor_raw_cover_eq
#print axioms replace_trans
#print axioms corridor_after_replace
theorem replace_trace_cover {u v:Label} {q:AFSelection.Actual.Raw} {qs:List AFSelection.Actual.Raw} {w:State} {c:Int}
    (hu:Valid u.v) (hv:Valid v.v)
    (rep:Replace u v)
    (hs:P2775Temporal.AFBridge.Station q.r)
    (tr:AFSelection.Actual.RawTrace v.v (q::qs) w c):
    ∃ ps z m,ps.map AFSelection.Actual.Raw.r=(q::qs).map AFSelection.Actual.Raw.r ∧
      AFSelection.Actual.RawTrace u.v ps z m∧Dom z w∧u.c+m≤v.c+c:=by
  rcases rep with ⟨dom,hcost⟩|⟨hm,hm',hk,hb,hcost⟩
  · obtain ⟨ps,z,m,hp,hr,hg,hd,hc⟩:=AFVirtualShort.trace_dom_greedy tr hu dom
    exact ⟨ps,z,m,hp,hr,hd,by omega⟩
  · obtain ⟨xs,w',c',hx,htr,hg,hd,hc⟩:=AFVirtualShort.trace_dom_greedy tr hv (by simp [Dom])
    cases xs with
    | nil=>simp at hx
    | cons q' xs=>
      have eq:q'.r=q.r:=(List.cons.inj hx).1
      have restRows:xs.map AFSelection.Actual.Raw.r=qs.map AFSelection.Actual.Raw.r:=(List.cons.inj hx).2
      cases htr with
      | @cons _ _ _ _ n legal tail =>
        have gx:q'.x=greedy q'.r v.v q'.p:=hg.1
        have gl:LegalAF q'.r v.v q'.p (greedy q'.r v.v q'.p):=by rwa [←gx]
        have hstation:P2775Temporal.AFBridge.Station q'.r:=by rwa [eq]
        obtain ⟨pick,hl,dom,hfee⟩:=AFVirtualShort.middle_first_dom hu hm hm' hk hb hstation gl
        rw [←gx] at dom hfee
        obtain ⟨ps,z,m,hp,hr,_,hd',hle⟩:=AFVirtualShort.trace_dom_greedy tail (out_valid hl) dom
        let a:AFSelection.Actual.Raw:=⟨q'.r,pick,greedy q'.r u.v pick⟩
        have final:=AFSelection.Actual.RawTrace.cons (q:=a) hl hr
        refine ⟨a::ps,z,_,by simp [a,eq,hp,restRows],final,dom_trans hd' hd,?_⟩
        change u.c+((fee q'.r pick (greedy q'.r u.v pick):Int)+cut (out q'.r u.v pick (greedy q'.r u.v pick))+m)≤v.c+c
        change (fee q'.r pick (greedy q'.r u.v pick):Int)+cut (out q'.r u.v pick (greedy q'.r u.v pick))≤
          (fee q'.r q'.p q'.x:Int)+cut (out q'.r v.v q'.p q'.x)+4 at hfee
        change (fee q'.r q'.p q'.x:Int)+cut (out q'.r v.v q'.p q'.x)+n≤c at hc
        omega

theorem replace_short_cover {u v:Label} {q:AFSelection.Actual.Raw} {qs:List AFSelection.Actual.Raw} {w:State} {c:Int}
    (hu:Valid u.v) (hv:Valid v.v) (rep:Replace u v)
    (hs:P2775Temporal.AFBridge.Station q.r)
    (tr:AFSelection.Actual.RawTrace v.v (q::qs) w c) (hz:w.b=0):
    ∃ ps z m,ps.map AFSelection.Actual.Raw.r=(q::qs).map AFSelection.Actual.Raw.r ∧
      AFSelection.Actual.RawTrace u.v ps z m∧z.b=0∧Dom z w∧u.c+m≤v.c+c:=by
  obtain ⟨ps,z,m,he,hr,dom,hfee⟩:=replace_trace_cover hu hv rep hs tr
  have valid:=AFMainLocal.raw_valid hr hu
  exact ⟨ps,z,m,he,hr,by have:=valid.2.2;have:=dom.1;omega,dom,hfee⟩
#print axioms replace_trace_cover
#print axioms replace_short_cover

open AFSelection.Actual (Raw RawTrace)
open AFKernelBridge
theorem raw_chain_forward {t u:State} {qs:List Raw} {c:Int}
    (tr:RawTrace t qs u c) (gr:AFShort.allGreedy t qs)
    (ord:∀ r∈qs.map Raw.r,Ordinary r) (hv:Valid t):
    ∃ y:Nat,y=(AFKernels.countTrue (qs.map fun q=>q.p.y==1)).toNat∧y≤qs.length∧u=batchOut t ((qs.map Raw.r).map Layer.realHole) y∧
      batchCost t ((qs.map Raw.r).map Layer.realHole) y≤c:=by
  -- Convert each actual original row to the same closed Greedy ordinary state.
  have aux : ∀ (t u:State) (qs:List Raw) (c:Int),RawTrace t qs u c→
      AFShort.allGreedy t qs→(∀ r∈qs.map Raw.r,Ordinary r)→Valid t→
      ∀ (S:AFKernels.State),pack S=t→
      ∃ ys:List Bool,ys=qs.map (fun q=>q.p.y==1)∧ys.length=qs.length∧
        pack (AFKernels.run S ((qs.map Raw.r).map Layer.realHole) ys)=u∧
        (AFKernels.run S ((qs.map Raw.r).map Layer.realHole) ys).cost=S.cost+c:=by
    intro t u qs c tr
    induction tr with
    | nil t=>
      intro gr ord hv S eq
      exact ⟨[],rfl,rfl,by simpa [AFKernels.run] using eq,by simp [AFKernels.run]⟩
    | @cons t q qs u n legal tail ih=>
      intro gr ord hv S eq
      have gq:q.x=greedy q.r t q.p:=gr.1
      have o:=ord q.r (by simp)
      have l:LegalAF q.r (pack S) q.p (greedy q.r (pack S) q.p):=by rw [eq,←gq];exact legal
      have matchQ:=ordinary_match q.r S q.p o l
      let y:Bool:=q.p.y==1
      let next:=AFKernels.step S q.r.realHole y
      have state:pack next=AFSelection.Actual.out q.r t q.p q.x:=by
        change pack next=P2775Temporal.AFBridge.out q.r t q.p q.x
        rw [gq,←eq]
        exact matchQ.1
      have valid:Valid (AFSelection.Actual.out q.r t q.p q.x):=out_valid legal
      obtain ⟨ys,hys,hlen,hs,hc⟩:=ih gr.2 (fun r rm=>ord r (by simp [rm])) valid next state
      refine ⟨y::ys,by simp [hys,y],by simp [hlen],?_,?_⟩
      · exact hs
      · change (AFKernels.run next ((qs.map Raw.r).map Layer.realHole) ys).cost=
            S.cost+((fee q.r q.p q.x:Int)+AFSelection.Actual.cut (AFSelection.Actual.out q.r t q.p q.x)+n)
        rw [hc]
        have cc:=matchQ.2
        change next.cost=S.cost+(fee q.r q.p (greedy q.r (pack S) q.p):Int)+P2775Temporal.AFBridge.cut (pack next) at cc
        rw [eq,←gq,state] at cc
        change next.cost=S.cost+(fee q.r q.p q.x:Int)+AFSelection.Actual.cut (AFSelection.Actual.out q.r t q.p q.x) at cc
        omega
  obtain ⟨ys,hys,hlen,hstate,hcost⟩:=aux t u qs c tr gr ord hv (liftState t 0) (pack_from t 0)
  let hs:=((qs.map Raw.r).map Layer.realHole)
  have len:hs.length=ys.length:=by simp [hs,hlen]
  let y:Nat:=(AFKernels.countTrue ys).toNat
  have cnt:=AFKernels.countTrue_bound ys
  have cy:AFKernels.countTrue ys=(y:Int):=by unfold y;omega
  have e:=batch_state_cost t hv hs ys len y cy
  change pack (AFKernels.run (liftState t 0) hs ys)=u at hstate
  change (AFKernels.run (liftState t 0) hs ys).cost=0+c at hcost
  refine ⟨y,by simp [y,hys],by omega,hstate.symm.trans e.1,?_⟩
  change batchCost t hs y≤c
  omega

theorem batch_same_key_dom {u v:State} (hu:Valid u) (hv:Valid v)
    (dom:Dom u v) (kb:key u=key v) (bb:u.b=v.b)
    (rs:List Bool) (y:Nat):
    Dom (batchOut u rs y) (batchOut v rs y)∧
      (v.a≥(rs.length:Int)→key (batchOut u rs y)=key (batchOut v rs y)∧
        (batchOut u rs y).b=(batchOut v rs y).b):=by
  have la:=dom.2.1
  have au:u.a≥v.a:=by unfold key at kb;omega
  unfold batchOut AFKernels.avail AFKernels.debt AFKernels.baseAvail AFKernels.signedDebt AFKernels.pos
  dsimp only [Dom,P2775Temporal.AFBridge.net,key]
  unfold key at kb
  constructor
  · simp only [Int.max_def]
    repeat' first | omega | constructor | split
  · intro saturated
    have su:(↑rs.length:Int)≤u.a:=by omega
    simp [Int.max_eq_right (show 0≤u.a-(rs.length:Int) by omega),Int.max_eq_right (show 0≤v.a-(rs.length:Int) by omega),Int.max_eq_left (show (rs.length:Int)-u.a≤0 by omega),Int.max_eq_left (show (rs.length:Int)-v.a≤0 by omega),bb]
    omega
#print axioms raw_chain_forward
#print axioms batch_same_key_dom
theorem trace_dom_greedy_same_p {u v w:State} {qs:List Raw} {c:Int}
    (h:RawTrace v qs w c) (hu:Valid u) (dom:Dom u v):
    ∃ ps z m,ps.map Raw.r=qs.map Raw.r ∧ ps.map Raw.p=qs.map Raw.p ∧ RawTrace u ps z m ∧
      AFShort.allGreedy u ps ∧ Dom z w ∧ m≤c := by
  induction h generalizing u with
  | nil=>exact ⟨[],u,0,rfl,rfl,.nil _,by simp [AFShort.allGreedy],dom,by omega⟩
  | @cons v q qs w n legal tail ih=>
    have copy:=legal_copy legal hu
    have glegal:=greedy_legal copy
    have gd:=dom_trans (greedy_dom copy) (dom_copy legal hu dom)
    have cc:=dom_cut (dom_copy legal hu dom)
    have ff:=fee_mono (r:=q.r) (p:=q.p) (x:=min u.a q.x) (y:=q.x)
        (by simp only [Int.min_def];split <;> omega)
    have cg:=greedy_step_cost copy
    obtain ⟨ps,z,m,he,hp,hr,hg,hd,hm⟩:=ih (out_valid glegal) gd
    let q':Raw:=⟨q.r,q.p,greedy q.r u q.p⟩
    have trace:=RawTrace.cons (q:=q') glegal hr
    refine ⟨q'::ps,z,_,by simp [q',he],by simp [q',hp],trace,?_,hd,?_⟩
    · exact ⟨rfl,hg⟩
    · change (fee q.r q.p (greedy q.r u q.p):Int)+cut (out q.r u q.p (greedy q.r u q.p))+m
        ≤(fee q.r q.p q.x:Int)+cut (out q.r v q.p q.x)+n
      change cut (out q.r u q.p (min u.a q.x))≤cut (out q.r v q.p q.x) at cc
      change (fee q.r q.p (greedy q.r u q.p):Int)+cut (out q.r u q.p (greedy q.r u q.p))≤(fee q.r q.p (min u.a q.x):Int)+cut (out q.r u q.p (min u.a q.x)) at cg
      omega
#print axioms trace_dom_greedy_same_p

open AFOrdinaryComplete

theorem net_key_mono {u v:State} (h:Dom u v):key u≤key v:=by
  have b:=h.1
  have n:=h.2.2
  unfold P2775Temporal.AFBridge.net at n
  unfold key
  omega

theorem ordinary_trace_cover (r:Layer) (rs tail:List Layer) (fs:List Label) (n P:Nat) (R:Int)
    (all:inputCap n P fs) (sta:P2775Temporal.AFBridge.Station r)
    (mh:midH rs tail≤n) (mt:midT rs tail≤n) (eh:endH tail≤n) (et:endT tail≤n)
    (kernel:StationKernels r fs (midH rs tail) (midT rs tail) R)
    (corrKernel:∀ q∈actualRuns (releaseCurves (stationDo r fs (midH rs tail) (midT rs tail) R) rs.length (H rs) (endH tail) (endT tail) (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release (endH tail) (endT tail) rs.length q))
    (hr:∀ r∈rs,Ordinary r)
    {v:Label} (hv:v∈fs) {q:Raw} {qs:List Raw} {u w:State} {a b c:Int}
    (rq:q.r=r) (rows:qs.map Raw.r=rs) (leg:LegalAF q.r v.v q.p q.x) (gr:q.x=greedy q.r v.v q.p)
    (ueq:u=AFSelection.Actual.out q.r v.v q.p q.x)
    (aeq:a=(fee q.r q.p q.x:Int)+AFSelection.Actual.cut u)
    (tr:RawTrace u qs w b) (grs:AFShort.allGreedy u qs)
    (post:P2775Temporal.AFBridge.Run w tail c):
    ∃ z∈ordinaryDo r rs tail fs R,∃ v',
      Valid v'.v ∧ Dom v'.v w ∧ Replace z v' ∧
      key z.v=key v'.v∧z.v.b=v'.v.b∧v'.c≤v.c+a+b ∧
      ((rs.length:Int)≤u.a→key z.v=key w∧z.v.b=w.b):=by
  let old:Label:=⟨u,v.c+a⟩
  have step:StepLabel r v old:=by
    have le:LegalAF r v.v q.p (greedy r v.v q.p):=by simpa [←rq,←gr] using leg
    have ev:u=AFBridge.out r v.v q.p (greedy r v.v q.p):=by
      rw [←rq,←gr]
      exact ueq
    have ec:v.c+a=v.c+(fee r q.p (greedy r v.v q.p):Int)+AFBridge.cut u:=by
      rw [←rq,←gr,aeq]
      simp [Int.add_assoc,AFSelection.Actual.cut]
    exact ⟨q.p,le,ev,ec⟩
  have runMid:=AFShort.rawTrace_append_run tr post
  rw [rows] at runMid
  have cap:OutCap old (midH rs tail) (midT rs tail):=
    ⟨AFZeroSmall.run_stock_capacity runMid,run_debt_capacity runMid⟩
  obtain ⟨p,pm,pk,pb,pdom,pc⟩:=station_sparse_dominates_eq r fs (midH rs tail) (midT rs tail) n P R all sta mh mt kernel hv step cap
  let ts:=stationDo r fs (midH rs tail) (midT rs tail) R
  have hh:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole<;>decide
  have capMid:inputCap n (P+r.side.length+3) ts:=(station_after_cap fs r.realHole.toNat r.side.length
      (midH rs tail) (midT rs tail) n P (prefixFee r) (actual (prefixFee r) R) all hh mt mh).2
  have pv:Valid p.v:=capMid.1 p pm
  by_cases empty:rs=[]
  · subst rs
    have z:qs=[]:=by cases qs<;>simp_all
    subst qs
    cases tr
    refine ⟨p,by simpa [ordinaryDo] using pm,p,pv,pdom,.inl ⟨⟨Int.le_refl _,Int.le_refl _,rfl⟩,Int.le_refl _⟩,rfl,rfl,?_,?_⟩
    · simpa [old] using pc
    · intro _
      exact ⟨pk,pb⟩
  · obtain ⟨ps,x,fee',pr,pp,ptr,pg,pd,pfee⟩:=trace_dom_greedy_same_p tr pv pdom
    have rows':ps.map Raw.r=rs:=pr.trans rows
    have ord':∀ t∈ps.map Raw.r,Ordinary t:=by rw [rows'];exact hr
    have ord0:∀ t∈qs.map Raw.r,Ordinary t:=by rwa [rows]
    have uv:Valid u:=by rw [ueq];exact out_valid leg
    obtain ⟨y,yeq,ylen,eq,fc⟩:=raw_chain_forward ptr pg ord' pv
    obtain ⟨Y,Yeq,Ylen,eq0,fc0⟩:=raw_chain_forward tr grs ord0 uv
    have yY:y=Y:=by
      have mapEq:ps.map (fun q=>q.p.y==1)=qs.map (fun q=>q.p.y==1):=by
        have e:=congrArg (List.map (fun (p:Pick)=>p.y==1)) pp
        simpa [List.map_map,Function.comp_def] using e
      rw [yeq,Yeq,mapEq]
    have len:y≤rs.length:=by
      have e:=congrArg List.length rows'
      simp at e
      omega
    rw [rows'] at eq fc
    rw [rows] at eq0 fc0
    let v':Label:=full rs p y
    have eqFull:=full_batch rs p pv y
    have vx:v'.v=x:=by
      change (full rs p y).v=x
      rw [eqFull]
      exact eq.symm
    have cost:v'.c≤v.c+a+b:=by
      change (full rs p y).c≤v.c+a+b
      rw [eqFull]
      change p.c+batchCost p.v (hs rs) y≤v.c+a+b
      change batchCost p.v (hs rs) y≤fee' at fc
      change p.c≤v.c+a at pc
      omega
    have validx:=AFMainLocal.raw_valid ptr pv
    have capX:OutCap v' (endH tail) (endT tail):=by
      obtain ⟨m,_,gr⟩:=greedy_complete post validx pd
      have cont:=greedy_sound gr
      change key v'.v≤_∧v'.v.b≤_
      rw [vx]
      exact ⟨AFZeroSmall.run_stock_capacity cont,run_debt_capacity cont⟩
    obtain ⟨z,zm,zk,zb,rep⟩:=corridor_after_replace rs ts (endH tail) (endT tail) n (P+r.side.length+3) R capMid eh et corrKernel pm y len capX
    have ne:rs.isEmpty=false:=by cases rs<;>simp_all
    have zm':z∈ordinaryDo r rs tail fs R:=by simpa [ordinaryDo,ne,chainDo,ts] using zm
    refine ⟨z,zm',v',by rw [vx];exact validx,by rw [vx];exact pd,rep,zk,zb,cost,?_⟩
    intro aLarge
    have m:=batch_same_key_dom pv uv pdom pk pb (hs rs) y
    have hh:(hs rs).length=rs.length:=by simp [hs]
    obtain ⟨ke,be⟩:=m.2 (by omega)
    change key z.v=key w∧z.v.b=w.b
    rw [←yY] at eq0
    change w=batchOut u (hs rs) y at eq0
    change x=batchOut p.v (hs rs) y at eq
    rw [eq0,zk,zb,vx,eq]
    exact ⟨ke,be⟩
#print axioms ordinary_trace_cover
end AFSparseReady
