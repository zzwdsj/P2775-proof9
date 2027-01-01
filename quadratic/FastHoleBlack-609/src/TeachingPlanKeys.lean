import TeachingReplayKeys
namespace TeachingPlanKeys
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open P2775Temporal.AFBridge P2775Temporal.Scan TeachingChoiceTrace TeachingReplayKeys

theorem plan_matrix_exact {T:RootedTree} {s:Nat} {Q:List ParkEntry} {E:Holes}
    {F:List Wire} {u k:List Nat} {b:List Supply} (g:FrontPlan T s Q E F u k b):
    ∃ M R Y raw, Matrix T s Q E u k b.length M R Y∧
      F.Perm (Scan.tagged false raw++Scan.tagged true R)∧
      (∀ x,x∈src M↔(false,x)∈b++F.map Prod.fst)∧
      frontPrice T s F u k b=matrixPrice T s u k M R:=by
  obtain ⟨L,R,perm⟩:=split_tags F
  obtain ⟨p,e⟩:=g.reorder perm (.refl _) (.refl _)
  let X:=b.map Prod.snd
  have eq:b=X.map (Prod.mk false):=by
    simp only [X,List.map_map]
    calc
      b=b.map id:=by simp
      _=b.map (Prod.mk false ∘ Prod.snd):=by
        apply List.map_inj_left.mpr
        intro x hx;exact Prod.ext (g.borrow _ hx).1 rfl
  have len:b.length=X.length:=(List.length_map _).symm
  rw [eq] at p
  refine ⟨_,_,_,L,len.symm ▸ block_matrix.mp p,perm,?_,?_⟩
  · intro x
    rw [((perm.map Prod.fst).append_left b).mem_iff,eq,block_sources (T.par s)]
    simp
  · unfold loadFee at e
    have same:frontPrice T s F u k b=frontPrice T s (Scan.tagged false L++Scan.tagged true R) u k b:=by omega
    rw [same,eq,block_price]

theorem matrix_layout_exact {T:RootedTree} {s d j:Nat} {A E:Holes} {t:EntryState} {Q:List ParkEntry}
    {F:List Wire} {u k Y:List Nat} {b:List Supply} {M R:PairList Nat}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A)
    (neg:t.b≤0) (debt:Debt T s A t.need E d j) (good:P2775Temporal.Good T s Q)
    (g:FrontPlan T s Q E F u k b) (sel:Selected T s Q E F b)
    (ha:u.length=t.a) (hl:k.length=t.l) (hc:b.length=t.b.natAbs)
    (mat:Matrix T s Q E u k b.length M R Y)
    (source:∀ x,x∈src M↔(false,x)∈b++F.map Prod.fst):
    ∃ L:Scan.Layout T s A,L.entry=t∧L.d=d∧L.Q=Q∧L.X=src M∧L.Y=Y∧
      L.P=timeline T s Q (src R) (u++(k++dst R))∧
      estimate T s L.X (List.replicate L.entry.b.natAbs (T.par s)++L.Y)+
      releaseBill T s L.P L.entry.a L.entry.l≤matrixPrice T s u k M R+cost (rebate T s) M:=by
  let P:=timeline T s Q (src R) (u++(k++dst R))
  have cal:Calendar T s Q P:=time_calendar good _ _
  obtain ⟨rel,uses⟩:=mat.timeline vs good
  obtain ⟨sch,cnt⟩:=mat.schedule cal rel uses
  have price:=mat.scheduled_lower vs ns cal rel uses
  rw [ha,hl] at cnt price
  rw [hc] at price
  have len:=mat.targets.length_eq
  simp only [dst,List.length_map,List.length_append,List.length_replicate,hc] at len
  have total:(src M).length=t.b.natAbs+Y.length:=by rw [src,List.length_map,len]
  have ix:P.map Pulse.idx=List.range' 1 (T.dep s):=by simp [P,timeline,Function.comp_def,pulseAt]
  have stops:∀ q∈P,q.stop=stopAt Q q.idx:=by
    intro q m
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp m
    rfl
  exact ⟨⟨t,Q,F,b,u,k,E,src M,Y,P,j,d,vs,ns,va,neg,debt,g,sel,mat.initND,source,total,
    sch,cnt,ix,stops⟩,rfl,rfl,rfl,rfl,rfl,rfl,price⟩

def sig (k:Key):Nat×Nat×Nat:=⟨k.1.idx,k.2.1,k.2.2⟩
def pulseSig (p:Pulse):Nat×Nat×Nat:=⟨p.idx,p.stop,p.emit.length⟩
def discardUse (x:Nat×Nat×Nat×Nat):Nat×Nat×Nat:=⟨x.1,x.2.1,x.2.2.2⟩

theorem replay_pulse_sig {es:List Receipt} {P:List Pulse}
    (h:es.map receiptKey=P.map pulseKey):
    (receiptKeys es).map sig=P.map pulseSig:=by
  have e:=congrArg (List.map discardUse) h
  simpa only [List.map_map,Function.comp_def,discardUse,receiptKey,pulseKey,
    receiptKeys,sig,TeachingReplayKeys.key,pulseSig] using e

theorem keys_first_real {T:RootedTree} {s p:Nat} {A:Holes} {t:EntryState} {ks:List Key}
    (vs:T.valid s) (ns:s≠T.root) (off:ArithmeticOffer T s A t p)
    (rowsEq:ks.map Prod.fst=Scan.rows T s A):
    (t.need=true→∀ k∈ks.head?,k.1.realHole=false∧k.1.idx=1)∧
      Consecutive 1 (ks.map Prod.fst):=by
  obtain ⟨r,rs,eq,idx,hole,order⟩:=rows_first (A:=A) vs ns
  obtain ⟨_,flag⟩:=offer_flags off
  constructor
  · intro hn k m
    cases ks with
    | nil=>simp at m
    | cons a ks=>
      simp at m
      subst k
      have e:a.1=r:=by rw [eq,List.map_cons,List.cons.injEq] at rowsEq;exact rowsEq.1
      have hreal:r.realHole=false:=hole.trans (flag hn)
      rw [e];exact ⟨hreal,idx⟩
  · rw [rowsEq,eq,consecutive_cons]
    exact ⟨idx,order⟩

-- Genuine front matching gives a greedily normalized run with precisely
-- the true positive-layer selected release and parking timeline.
theorem front_plan_key_run {T:RootedTree} {s d p:Nat} {A E:Holes} {t:EntryState} {Q:List ParkEntry}
    {F:List Wire} {u k:List Nat} {b:List Supply}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A)
    (off:ArithmeticOffer T s A t p) (neg:t.b≤0)
    (debit:RealDebit T s A t.need E d) (good:P2775Temporal.Good T s Q)
    (g:FrontPlan T s Q E F u k b) (sel:Selected T s Q E F b)
    (ha:u.length=t.a) (hl:k.length=t.l) (hc:b.length=t.b.natAbs):
    ∃ rs f R raw, F.Perm (Scan.tagged false raw++Scan.tagged true R)∧
      ChoiceGreedy (initial t) rs f∧rs.map Prod.fst=Scan.rows T s A∧
      (keys rs).map sig=(timeline T s Q (src R) (u++(k++dst R))).map pulseSig∧
      f≤(d:Int)+2*Q.length+frontPrice T s F u k b:=by
  obtain ⟨j,debt⟩:=debt_exists debit
  obtain ⟨M,R,Y,raw,mat,pm,source,price⟩:=plan_matrix_exact g
  obtain ⟨L,et,ed,eq,ex,ey,lp,low⟩:=matrix_layout_exact vs ns va neg debt good g sel ha hl hc mat source
  obtain ⟨es,n,r,link,fit⟩:=L.replay
  have bill:=L.bill r link fit
  have rebates:=L.rebates (c:=b.length) r fit ex (by rw [ey];exact mat.targets)
  have bound:n≤d+2*Q.length+frontPrice T s F u k b:=by
    rw [←ed,←eq,price];omega
  have sk:=replay_key_run r
  rw [et] at sk
  have e:(receiptKeys es).map Prod.fst=Scan.rows T s A:=by rw [receipt_key_layers,r.layers]
  have ⟨fr,ord⟩:=keys_first_real vs ns off e
  obtain ⟨rs,f,h,keyEq,le⟩:=keys_to_greedy sk fr ord
  refine ⟨rs,f,R,raw,pm,h,?_,?_,by omega⟩
  · have x:=congrArg (List.map Prod.fst) keyEq
    simp only [keys,List.map_map,Function.comp_def,TeachingReplayKeys.key] at x
    change rs.map Prod.fst=(receiptKeys es).map Prod.fst at x
    exact x.trans e
  · rw [keyEq,replay_pulse_sig link,lp]

#print axioms plan_matrix_exact
#print axioms matrix_layout_exact
#print axioms replay_pulse_sig
#print axioms keys_first_real
#print axioms front_plan_key_run
end TeachingPlanKeys
