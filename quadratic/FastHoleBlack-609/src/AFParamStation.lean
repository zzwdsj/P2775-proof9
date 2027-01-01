import AFParamInitial
namespace AFParamStation
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged
open AFSparse AFSparseSource AFPhysicalCorridor AFOrdinaryPhysical AFOrdinaryShort AFSparseCorridor AFSparseReady AFOrdinaryComplete
open AFSelection.Actual AFPricePhysical AFMainLocal AFKernelBridge
abbrev Label:=P2775Temporal.AFBridge.Label
abbrev out:=AFSparseSource.out
abbrev cut:=AFSparseSource.cut

def paramDo (n:Nat) (r:Layer) (rs tail:List Layer) (fs:List Label) (R:Int):List Label:=
  let ts:=stationDo r fs (min n (midH rs tail)) (min n (midT rs tail)) R
  if rs.isEmpty then ts else chainDo rs ts (min n (endH tail)) (min n (endT tail)) R

theorem cap_out {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    {B n:Nat} (opt:TeachingOptFilter.Opt T W B) (hc:OptimalCappedBudget.cap G W≤n)
    {pre tail:List Layer} (shape:pre++tail=Scan.rows T W.robot W.holes)
    {v:Label} {c:Int} (real:RealEntry T W.robot W.holes pre (asEntry v))
    (run:AFBridge.Run v.v tail c) (bound:v.c+c+T.dep W.robot≤(B:Int)):
    OutCap v (min n (endH tail)) (min n (endT tail)):=by
  have h:=AFUniversalResult.real_entry_optimal_cap G vs ns va ha shape real run bound opt
  have a:=AFZeroSmall.run_stock_capacity run
  have b:=run_debt_capacity run
  have valid:=real_entry_valid real
  change Valid v.v at valid
  change v.v.a.toNat+v.v.l.toNat≤_∧v.v.b.toNat≤_ at h
  unfold OutCap key endH endT
  unfold Valid at valid
  unfold key at a
  simp only [Nat.min_def]
  split <;> split <;> omega

theorem ordinary_trace_cover {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (B:Nat) (opt:TeachingOptFilter.Opt T W B) (pre:List Layer) (r:Layer) (rs tail:List Layer) (fs:List Label) (n P:Nat) (R:Int)
    (hc:OptimalCappedBudget.cap G W≤n)
    (shape:pre++[r]++rs++tail=Scan.rows T W.robot W.holes)
    (all:inputCap n P fs) (sta:P2775Temporal.AFBridge.Station r)
    
    (kernel:StationKernels r fs (min n (midH rs tail)) (min n (midT rs tail)) R)
    (corrKernel:∀ q∈actualRuns (releaseCurves (stationDo r fs (min n (midH rs tail)) (min n (midT rs tail)) R) rs.length (H rs) (min n (endH tail)) (min n (endT tail)) (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release (min n (endH tail)) (min n (endT tail)) rs.length q))
    (hr:∀ r∈rs,Ordinary r)
    {v:Label} (hv:v∈fs) {q:Raw} {qs:List Raw} {u w:State} {a b c:Int}
    (rq:q.r=r) (rows:qs.map Raw.r=rs) (leg:LegalAF q.r v.v q.p q.x) (gr:q.x=greedy q.r v.v q.p)
    (ueq:u=AFSelection.Actual.out q.r v.v q.p q.x)
    (aeq:a=(fee q.r q.p q.x:Int)+AFSelection.Actual.cut u)
    (tr:RawTrace u qs w b) (grs:AFShort.allGreedy u qs)
    (post:P2775Temporal.AFBridge.Run w tail c)
    (real:∀ v∈fs,AFPricePhysical.RealEntry T W.robot W.holes pre (AFMainLocal.asEntry v))
    (bound:v.c+a+b+c+T.dep W.robot≤(B:Int)):
    ∃ z∈paramDo n r rs tail fs R,∃ v',
      Valid v'.v ∧ Dom v'.v w ∧ Replace z v' ∧
      key z.v=key v'.v∧z.v.b=v'.v.b∧v'.c≤v.c+a+b ∧
      ((rs.length:Int)≤u.a→key z.v=key w∧z.v.b=w.b):=by
  have mh: min n (midH rs tail)≤n:=Nat.min_le_left _ _
  have mt: min n (midT rs tail)≤n:=Nat.min_le_left _ _
  have eh: min n (endH tail)≤n:=Nat.min_le_left _ _
  have et: min n (endT tail)≤n:=Nat.min_le_left _ _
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
  have realMid:=step_label_real (real v hv) step
  have midShape: (pre++[r])++(rs++tail)=Scan.rows T W.robot W.holes:=by simpa [List.append_assoc] using shape
  have cap:OutCap old (min n (midH rs tail)) (min n (midT rs tail)):=by
    apply cap_out G vs ns va ha opt hc midShape realMid runMid
    change v.c+a+(b+c)+T.dep W.robot≤(B:Int)
    omega
  obtain ⟨p,pm,pk,pb,pdom,pc⟩:=station_sparse_dominates_eq r fs (min n (midH rs tail)) (min n (midT rs tail)) n P R all sta mh mt kernel hv step cap
  let ts:=stationDo r fs (min n (midH rs tail)) (min n (midT rs tail)) R
  have hh:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole<;>decide
  have capMid:inputCap n (P+r.side.length+3) ts:=(station_after_cap fs r.realHole.toNat r.side.length
      (min n (midH rs tail)) (min n (midT rs tail)) n P (prefixFee r) (actual (prefixFee r) R) all hh mt mh).2
  have pv:Valid p.v:=capMid.1 p pm
  have preal:AFPricePhysical.RealEntry T W.robot W.holes (pre++[r]) (AFMainLocal.asEntry p):=
    station_after_real r fs _ _ n P _ all sta mh mt real p pm
  by_cases empty:rs=[]
  · subst rs
    have z:qs=[]:=by cases qs<;>simp_all
    subst qs
    cases tr
    refine ⟨p,by simpa [paramDo] using pm,p,pv,pdom,.inl ⟨⟨Int.le_refl _,Int.le_refl _,rfl⟩,Int.le_refl _⟩,rfl,rfl,?_,?_⟩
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
    have capX:OutCap v' (min n (endH tail)) (min n (endT tail)):=by
      obtain ⟨m,mle,gr⟩:=greedy_complete post validx pd
      have cont:=greedy_sound gr
      have realX:AFPricePhysical.RealEntry T W.robot W.holes (pre++[r]++rs) (AFMainLocal.asEntry v'):=chain_send_real preal hr y len
      have cont':AFBridge.Run v'.v tail m:=by rw [vx]; exact cont
      apply cap_out G vs ns va ha opt hc shape realX cont'
      change v'.c+m+T.dep W.robot≤(B:Int)
      have le:m≤c:=by omega
      omega
    obtain ⟨z,zm,zk,zb,rep⟩:=corridor_after_replace rs ts (min n (endH tail)) (min n (endT tail)) n (P+r.side.length+3) R capMid eh et corrKernel pm y len capX
    have ne:rs.isEmpty=false:=by cases rs<;>simp_all
    have zm':z∈paramDo n r rs tail fs R:=by simpa [paramDo,ne,chainDo,ts] using zm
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

#print axioms cap_out
#print axioms ordinary_trace_cover
end AFParamStation

