import AFPhysicalBatch
import AFOrdinarySite
import AFStationKernel
namespace AFOrdinaryPhysical
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFPrice AFPricePhysical AFMainLocal
abbrev Label:=P2775Temporal.AFBridge.Label
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

-- Reconstruct a real legal pick from each integer station request.
def mkPick (z y m:Int):Pick:=⟨0,m.toNat,z.toNat,0,y.toNat⟩
theorem mk_pick_legal (r:Layer) (v:Label) (z y m:Int)
    (hv:Valid v.v) (hs:P2775Temporal.AFBridge.Station r)
    (hy:(z,y)∈stationPairs) (hm:0≤m∧m≤r.side.length):
    LegalAF r v.v (mkPick z y m) (greedy r v.v (mkPick z y m)):=by
  obtain ⟨hz,hy0,hy1⟩:=station_pair_valid z y hy
  have hcastZ:(z.toNat:Int)=z:=by omega
  have hcastY:(y.toNat:Int)=y:=by omega
  have hcastM:(m.toNat:Int)=m:=by omega
  have leg:LegalAF r v.v (mkPick z y m) 0:=by
    refine ⟨hv,rfl,?_,?_,?_,?_,by omega,hv.1,?_,?_⟩
    · change m.toNat≤r.side.length;omega
    · change z.toNat≤r.canStop;have :=hs.1;omega
    · change z.toNat≤1;omega
    · intro h;rw [hs.2] at h;contradiction
    · change 0≤1+(z.toNat:Int);omega
    · change y.toNat≤1+z.toNat;omega
  exact greedy_legal leg

def prefixFee (r:Layer) (m:Int):Int:=(r.side.take m.toNat).sum

theorem exact_station_step {r:Layer} {v w:Label} {z y m:Int} {holes tasks:Nat}
    (hv:Valid v.v) (hs:P2775Temporal.AFBridge.Station r)
    (hy:(z,y)∈stationPairs)
    (h:stationExactOne v r.realHole.toNat z y m r.side.length holes tasks (prefixFee r)=some w):
    StepLabel r v w:=by
  unfold stationExactOne at h
  split at h
  · contradiction
  · rename_i hm
    have hc:0≤m∧m≤r.side.length:=by omega
    let p:=mkPick z y m
    have legal:=mk_pick_legal r v z y m hv hs hy hc
    obtain ⟨hz,hy0,hy1⟩:=station_pair_valid z y hy
    have castz:(p.stop:Int)=z:=by unfold p mkPick;dsimp;omega
    have casty:(p.y:Int)=y:=by unfold p mkPick;dsimp;omega
    have castm:(p.m:Int)=m:=by unfold p mkPick;dsimp;omega
    have hgreedy:=AFStation.greedy_bridge r v.v p
    rw [castz,castm] at hgreedy
    have hg:greedy r v.v p=min v.v.a (1+z-(if z=1 ∧ m≠0 ∧ v.v.b<(r.realHole.toNat:Int)+m then 1 else 0)):=by
      rw [hgreedy]
      unfold AFStation.greedyI
      by_cases hzero:m=0
      · simp [hzero]
      · have hpos:0<m:=by omega
        simp [hzero,hpos]
    have ha:=AFStation.unlock_bridge r v.v p legal.bit (greedy r v.v p)
    have hl:=AFStation.lock_bridge r v.v p legal.bit (greedy r v.v p)
    have hfee:=AFStation.fee_bridge r v.v p (greedy r v.v p) v.c legal
    rw [castz] at ha hl
    rw [casty] at hl
    rw [castz,casty,castm] at hfee
    have hbal:balance r v.v p (greedy r v.v p)=
        - (v.v.b+1+z-greedy r v.v p-r.realHole.toNat-m):=by
      unfold balance;rw [castz,castm];omega
    rw [hbal] at ha
    have hb:(out r v.v p (greedy r v.v p)).b=max (v.v.b+1+z-greedy r v.v p-r.realHole.toNat-m) 0:=by
      change max 0 (-balance r v.v p (greedy r v.v p))=_
      rw [hbal];omega
    let X:=greedy r v.v p
    let B:=v.v.b+(1+z)-X-r.realHole.toNat-m
    let A:=v.v.a-X+z*v.v.l+max 0 (-B)
    let L:=stationL v z y
    let C:=max B 0
    let F:=stationFee v z y+prefixFee r m-2*(if z=1 ∧ m≠0 ∧ X<2 then 1 else 0)+A+L+C
    dsimp only at h
    rw [←hg] at h
    change (if A+L≤(tasks:Int)∧C≤(holes:Int) then some ⟨⟨A,L,C⟩,F⟩ else none)=some w at h
    by_cases hcap:A+L≤(tasks:Int)∧C≤(holes:Int)
    · rw [if_pos hcap] at h
      have eq:=Option.some.inj h
      rw [←eq]
      have hstate:(⟨A,L,C⟩:State)=out r v.v p X:=by
        apply AFStation.state_ext
        · change A=(out r v.v p X).a
          rw [ha]
          dsimp [A,B,X];omega
        · simpa [L,stationL,AFStation.lock] using hl.symm
        · change C=(out r v.v p X).b
          rw [hb]
          dsimp [C,B,X];omega
      have hfee':v.c+(fee r p X:Int)=stationFee v z y+prefixFee r m-2*(if z=1∧m≠0∧X<2 then 1 else 0):=by
        change v.c+(fee r p X:Int)=AFStation.costI v.c (prefixFee r m) z y X m at hfee
        rw [hfee]
        unfold AFStation.costI stationFee
        by_cases hh:m=0
        · simp [hh]
          omega
        · have hpos:0<m:=by omega
          simp [hh,hpos]
          omega
      refine ⟨p,legal,hstate,?_⟩
      change F=v.c+fee r p X+cut ⟨A,L,C⟩
      rw [hfee']
      change F=(stationFee v z y+prefixFee r m-2*(if z=1∧m≠0∧X<2 then 1 else 0))+(A+L+C)
      unfold F
      omega
    · rw [if_neg hcap] at h
      contradiction

#print axioms mk_pick_legal
#print axioms exact_station_step

theorem debt_curve_step {r:Layer} {v:Label} {z y x:Int} {holes tasks:Nat} {c:CurveRecord}
    (hv:Valid v.v) (hs:P2775Temporal.AFBridge.Station r) (hy:(z,y)∈stationPairs)
    (h:stationDebtOne v r.realHole.toNat z y r.side.length holes tasks=some c)
    (hm:1≤x-c.shift∧x-c.shift≤r.side.length) (hx:x≤0):
    StepLabel r v (curveSend .debt (prefixFee r) c x):=by
  let m:=x-c.shift
  have fields:=station_fields v r.realHole.toNat z y hv (by cases r.realHole <;> simp) hy
  unfold stationDebtOne at h
  dsimp only at h
  split at h
  · have eq:=Option.some.inj h
    have hsft:c.shift=-(stationR v r.realHole.toNat z):=by rw [←eq]
    have hma:0≤m∧m≤r.side.length:=by dsimp [m];omega
    let p:=mkPick z y m
    have legal:=mk_pick_legal r v z y m hv hs hy hma
    obtain ⟨hz,hy0,hy1⟩:=station_pair_valid z y hy
    have castz:(p.stop:Int)=z:=by unfold p mkPick;dsimp;omega
    have casty:(p.y:Int)=y:=by unfold p mkPick;dsimp;omega
    have castm:(p.m:Int)=m:=by unfold p mkPick;dsimp;omega
    have hr:(p.m:Int)≤AFStation.r0 v.v.a v.v.b r.realHole.toNat p.stop:=by
      rw [castm,castz]
      change m≤stationR v r.realHole.toNat z
      dsimp [m];omega
    have hmp:0<p.m:=by change 0<m.toNat;dsimp [m];omega
    obtain ⟨he,hfee⟩:=AFStation.debt_out_bridge r v.v p v.c legal hmp hr
    rw [castz,casty,castm] at he hfee
    have hpref:(r.side.take p.m).sum=(r.side.take m.toNat).sum:=rfl
    rw [hpref] at hfee
    have hstate:(curveSend .debt (prefixFee r) c x).v=out r v.v p (greedy r v.v p):=by
      change _=P2775Temporal.AFBridge.out r v.v p (greedy r v.v p)
      rw [he]
      rw [←eq]
      unfold curveSend
      dsimp only
      have hk:0≤stationA v z+stationL v z y:=by omega
      have hcast:((stationA v z+stationL v z y).toNat:Int)=stationA v z+stationL v z y:=by omega
      rw [hcast]
      apply AFStation.state_ext
      · rfl
      · change stationA v z+stationL v z y-stationA v z=AFStation.lock v.v.l z y
        unfold stationL AFStation.lock
        omega
      · change -x=AFStation.r0 v.v.a v.v.b r.realHole.toNat z-m
        change -x=stationR v r.realHole.toNat z-m
        dsimp [m];omega
    refine ⟨p,legal,hstate,?_⟩
    rw [hstate]
    change (curveSend .debt (prefixFee r) c x).c=v.c+(fee r p (greedy r v.v p):Int)+P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r v.v p (greedy r v.v p))
    rw [hfee]
    rw [←eq]
    unfold curveSend
    dsimp only
    have hk:0≤stationA v z+stationL v z y:=by omega
    have hcast:((stationA v z+stationL v z y).toNat:Int)=stationA v z+stationL v z y:=by omega
    rw [hcast]
    have heq:m=x+stationR v r.realHole.toNat z:=by dsimp [m];omega
    rw [show x- -stationR v r.realHole.toNat z=m by omega]
    change stationFee v z y-2*(if z=1∧min v.v.a (1+z)<2 then 1 else 0)+prefixFee r m+(stationA v z+stationL v z y)-x
      =AFStation.debtFee v.v.a v.v.l v.v.b r.realHole.toNat z y m v.c (r.side.take m.toNat).sum
    unfold AFStation.debtFee AFStation.costI AFStation.k0 AFStation.a0 AFStation.lock AFStation.r0 AFStation.x0
    unfold stationA stationL stationFee prefixFee
    have hmpos:0<m:=by dsimp [m];omega
    simp [hmpos]
    unfold stationR at heq
    omega
  · contradiction

#print axioms debt_curve_step

theorem extra_curve_step {r:Layer} {v:Label} {z y x:Int} {holes tasks:Nat} {c:CurveRecord}
    (hv:Valid v.v) (hs:P2775Temporal.AFBridge.Station r) (hy:(z,y)∈stationPairs)
    (h:stationExtraOne v r.realHole.toNat z y r.side.length tasks=some c)
    (hm:1≤x-c.shift∧x-c.shift≤r.side.length) (hx:(c.fixed:Int)+2≤x):
    StepLabel r v (curveSend .extra (prefixFee r) c x):=by
  let m:=x-c.shift
  let inc:=stationInc v z
  let K:=stationK v z y+inc
  let R:=stationR v r.realHole.toNat z+inc
  let L:=stationL v z y
  have fields:=station_fields v r.realHole.toNat z y hv (by cases r.realHole <;> simp) hy
  have hK:0≤K:=by unfold K stationK inc;omega
  have hcastK:(K.toNat:Int)=K:=by omega
  unfold stationExtraOne at h
  dsimp only at h
  split at h
  · have eq:=Option.some.inj h
    have hsft:c.shift=K-R:=by rw [←eq]
    have hfixed:c.fixed=K.toNat:=by rw [←eq]
    have hma:0≤m∧m≤r.side.length:=by dsimp [m];omega
    let p:=mkPick z y m
    have legal:=mk_pick_legal r v z y m hv hs hy hma
    obtain ⟨hz,hy0,hy1⟩:=station_pair_valid z y hy
    have castz:(p.stop:Int)=z:=by unfold p mkPick;dsimp;omega
    have casty:(p.y:Int)=y:=by unfold p mkPick;dsimp;omega
    have castm:(p.m:Int)=m:=by unfold p mkPick;dsimp;omega
    have hr:AFStation.rb v.v.a v.v.b r.realHole.toNat p.stop+2≤(p.m:Int):=by
      rw [castm,castz]
      change R+2≤m
      rw [hfixed,hcastK] at hx
      dsimp [m];omega
    have hmp:0<p.m:=by change 0<m.toNat;dsimp [m];omega
    obtain ⟨he,hfee⟩:=AFStation.surplus_out_bridge r v.v p v.c legal hmp hr
    rw [castz,casty,castm] at he hfee
    have h:((r.side.take p.m).sum)=((r.side.take m.toNat).sum):=rfl
    rw [h] at hfee
    have hxSpend:(if inc=1 then 1 else min v.v.a (1+z))=AFStation.xb v.v.a z:=by
      unfold inc stationInc AFStation.xb AFStation.x0 AFStation.delta AFStation.switch
      split <;> rename_i hb
      · simp [hb,Int.min_def];omega
      · simp [hb]
    have hstate:(curveSend .extra (prefixFee r) c x).v=out r v.v p (greedy r v.v p):=by
      change _=P2775Temporal.AFBridge.out r v.v p (greedy r v.v p)
      rw [he,←eq]
      unfold curveSend
      dsimp only
      apply AFStation.state_ext
      · change x+ -L=AFStation.kb v.v.a v.v.l z y+m-AFStation.rb v.v.a v.v.b r.realHole.toNat z-AFStation.lock v.v.l z y
        change x+ -L=K+m-R-L
        dsimp [m];omega
      · change - -L=AFStation.lock v.v.l z y
        change - -L=L
        omega
      · rfl
    refine ⟨p,legal,hstate,?_⟩
    rw [hstate]
    change (curveSend .extra (prefixFee r) c x).c=v.c+(fee r p (greedy r v.v p):Int)+P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r v.v p (greedy r v.v p))
    rw [hfee,←eq]
    unfold curveSend
    dsimp only
    change (stationFee v z y-2*(if z=1∧(if inc=1 then 1 else min v.v.a (1+z))<2 then 1 else 0))+prefixFee r (x-(K-R))+x=_
    have heq:m=x-(K-R):=by dsimp [m];omega
    rw [←heq,hxSpend]
    unfold AFStation.surplusFee AFStation.costI
    have hk:AFStation.kb v.v.a v.v.l z y=K:=rfl
    have hrr:AFStation.rb v.v.a v.v.b r.realHole.toNat z=R:=rfl
    rw [hk,hrr]
    unfold prefixFee stationFee
    have hmpos:0<m:=by dsimp [m];omega
    simp [hmpos]
    omega
  · contradiction

#print axioms extra_curve_step

theorem station_raw_step_sound (r:Layer) (fs:List Label) (holes tasks n P:Nat)
    (sel:SelectorRule) (all:inputCap n P fs)
    (hs:P2775Temporal.AFBridge.Station r) (hn:holes≤n) (ht:tasks≤n):
    ∀ w∈stationRaw fs r.realHole.toNat r.side.length holes tasks (prefixFee r) sel,
      ∃ v∈fs,StepLabel r v w:=by
  have bit:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole<;>simp
  have debt:=debt_input_facts fs r.realHole.toNat r.side.length holes tasks n P all bit ht
  have extra:=extra_input_facts fs r.realHole.toNat r.side.length tasks n P all bit ht
  have dc:curveCap n (stationDebtCurves fs r.realHole.toNat r.side.length holes tasks):=fun c hc=>⟨(debt c hc).1,(debt c hc).2.1⟩
  have ec:curveCap n (stationExtraCurves fs r.realHole.toNat r.side.length tasks):=fun c hc=>⟨(extra c hc).1,(extra c hc).2.1⟩
  intro w hw
  unfold stationRaw at hw
  rcases List.mem_append.mp hw with first|extraMem
  · rcases List.mem_append.mp first with direct|debtMem
    · unfold stationDirectLabels at direct
      obtain ⟨v,hv,hvout⟩:=List.mem_flatMap.mp direct
      obtain ⟨zy,hzy,hm⟩:=List.mem_flatMap.mp hvout
      obtain ⟨m,hmreq,hout⟩:=List.mem_filterMap.mp hm
      exact ⟨v,hv,exact_station_step (all.1 v hv) hs hzy hout⟩
    · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp debtMem
      obtain ⟨run,hRun,src,eq,lo,hi,feas,feas',ta⟩:=
        batch_pick_facts n .debt holes tasks r.side.length _ dc sel p hp
      obtain ⟨v,hv,z,y,hzy,hcurve⟩:=debt_source_witness fs r.realHole.toNat r.side.length holes tasks _ src
      have hm:1≤p.row-p.curve.shift∧p.row-p.curve.shift≤r.side.length:=⟨feas,feas'⟩
      exact ⟨v,hv,debt_curve_step (all.1 v hv) hs hzy hcurve hm hi⟩
  · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp extraMem
    obtain ⟨run,hRun,src,eq,lo,hi,feas,feas',ta⟩:=
      batch_pick_facts n .extra holes tasks r.side.length _ ec sel p hp
    obtain ⟨v,hv,z,y,hzy,hcurve⟩:=extra_source_witness fs r.realHole.toNat r.side.length tasks _ src
    have hm:1≤p.row-p.curve.shift∧p.row-p.curve.shift≤r.side.length:=⟨feas,feas'⟩
    have low:((p.curve.fixed:Int)+2)≤p.row:=by
      change ((run.first.fixed:Int)+2)≤p.row at lo
      change p.curve.fixed=run.first.fixed at eq
      rwa [←eq] at lo
    exact ⟨v,hv,extra_curve_step (holes:=holes) (all.1 v hv) hs hzy hcurve hm low⟩

theorem station_after_step_sound (r:Layer) (fs:List Label) (holes tasks n P:Nat)
    (sel:SelectorRule) (all:inputCap n P fs)
    (hs:P2775Temporal.AFBridge.Station r) (hn:holes≤n) (ht:tasks≤n):
    ∀ w∈stationAfter fs r.realHole.toNat r.side.length holes tasks (prefixFee r) sel,
      ∃ v∈fs,StepLabel r v w:=fun w hw=>station_raw_step_sound r fs holes tasks n P sel all hs hn ht w (compress_sound hw)

theorem step_label_real {T:RootedTree} {s:Nat} {A:Holes} {pre:List Layer}
    {r:Layer} {v w:Label} (real:RealEntry T s A pre (asEntry v)) (h:StepLabel r v w):
    RealEntry T s A (pre++[r]) (asEntry w):=by
  obtain ⟨p,lp,ev,ec⟩:=h
  have hh:=append_real_step real lp
  change RealEntry T s A (pre++[r]) ⟨out r v.v p (greedy r v.v p),v.c+fee r p (greedy r v.v p)+cut (out r v.v p (greedy r v.v p))⟩ at hh
  change RealEntry T s A (pre++[r]) ⟨w.v,w.c⟩
  rw [ec,ev]
  exact hh

theorem station_after_real {T:RootedTree} {s:Nat} {A:Holes} {pre:List Layer}
    (r:Layer) (fs:List Label) (holes tasks n P:Nat)
    (sel:SelectorRule) (all:inputCap n P fs)
    (hs:P2775Temporal.AFBridge.Station r) (hn:holes≤n) (ht:tasks≤n)
    (real:∀ v∈fs,RealEntry T s A pre (asEntry v)):
    ∀ w∈stationAfter fs r.realHole.toNat r.side.length holes tasks (prefixFee r) sel,
      RealEntry T s A (pre++[r]) (asEntry w):=by
  intro w hw
  obtain ⟨v,hv,hstep⟩:=station_after_step_sound r fs holes tasks n P sel all hs hn ht w hw
  exact step_label_real (real v hv) hstep

#print axioms station_raw_step_sound
#print axioms station_after_step_sound
#print axioms station_after_real

open AFKernelBridge
open AFSelection.Actual (Raw RawTrace)

theorem ordinary_trace (rs:List Layer) (s:AFKernels.State) (ys:List Bool)
    (hr:∀ r∈rs,Ordinary r) (hv:Valid (pack s)) (hy:ys.length=rs.length):
    ∃ qs:List Raw,qs.map Raw.r=rs∧RawTrace (pack s) qs
      (pack (AFKernels.run s (rs.map Layer.realHole) ys))
      ((AFKernels.run s (rs.map Layer.realHole) ys).cost-s.cost):=by
  induction rs generalizing s ys with
  | nil=>
    cases ys with
    | nil=>exact ⟨[],rfl,by simpa [AFKernels.run] using RawTrace.nil (pack s)⟩
    | cons y ys=>simp at hy
  | cons r rs ih=>
    cases ys with
    | nil=>simp at hy
    | cons y ys=>
      have hOrd:=hr r (by simp)
      have hl:=ordinary_pick r (pack s) hOrd hv y
      have he:((chosen y).y==1)=y:=by cases y<;>rfl
      obtain ⟨hstate,hc⟩:=ordinary_match r s (chosen y) hOrd hl
      simp only [he] at hstate hc
      let t:=AFKernels.step s r.realHole y
      have hvalid:Valid (pack t):=by rw [hstate];exact out_valid hl
      obtain ⟨qs,hq,htrace⟩:=ih t ys (fun r hm=>hr r (by simp [hm])) hvalid (by simpa using hy)
      let q:Raw:=⟨r,chosen y,greedy r (pack s) (chosen y)⟩
      rw [hstate] at htrace
      have hh:=RawTrace.cons (q:=q) hl htrace
      refine ⟨q::qs,by simp [q,hq],?_⟩
      have hcost:(fee r (chosen y) (greedy r (pack s) (chosen y)):Int)+cut (out r (pack s) (chosen y) (greedy r (pack s) (chosen y)))+
          ((AFKernels.run t (rs.map Layer.realHole) ys).cost-t.cost)
        =(AFKernels.run s ((r::rs).map Layer.realHole) (y::ys)).cost-s.cost:=by
        change t.cost=s.cost+(fee r (chosen y) (greedy r (pack s) (chosen y)):Int)+cut (pack t) at hc
        rw [hstate] at hc
        change t.cost=s.cost+(fee r (chosen y) (greedy r (pack s) (chosen y)):Int)+cut (out r (pack s) (chosen y) (greedy r (pack s) (chosen y))) at hc
        change _=(AFKernels.run t (rs.map Layer.realHole) ys).cost-s.cost
        omega
      change RawTrace (pack s) (q::qs) (pack (AFKernels.run s ((r::rs).map Layer.realHole) (y::ys)))
        ((AFKernels.run s ((r::rs).map Layer.realHole) (y::ys)).cost-s.cost)
      rw [←hcost]
      exact hh

theorem chain_batch_trace (t:State) (rs:List Layer) (hv:Valid t)
    (hr:∀ r∈rs,Ordinary r) (Y:Nat) (hY:Y≤rs.length):
    ∃ qs:List Raw,qs.map Raw.r=rs∧RawTrace t qs (batchOut t (rs.map Layer.realHole) Y) (batchCost t (rs.map Layer.realHole) Y):=by
  let hs:=rs.map Layer.realHole
  have hy:Y≤hs.length:=by simpa [hs] using hY
  let ys:=AFKernels.lastReleases hs.length Y
  have hlen:ys.length=rs.length:=by rw [(AFKernels.lastReleases_spec hs.length Y hy).1];simp [hs]
  obtain ⟨qs,hq,htr⟩:=ordinary_trace rs (liftState t 0) ys hr (by simpa [pack_from] using hv) hlen
  have he:=batch_realize t hv hs Y hy
  change RawTrace (pack (liftState t 0)) qs (pack (AFKernels.run (liftState t 0) hs ys)) ((AFKernels.run (liftState t 0) hs ys).cost-(liftState t 0).cost) at htr
  rw [pack_from,he.1,he.2,show (liftState t 0).cost=0 from rfl,Int.sub_zero] at htr
  exact ⟨qs,hq,htr⟩

theorem append_trace_real {T:RootedTree} {s:Nat} {A:Holes} {pre rs:List Layer}
    {v:Entry} {w:State} {c:Int} {qs:List Raw}
    (he:RealEntry T s A pre v) (hr:RawTrace v.state qs w c) (hrows:qs.map Raw.r=rs):
    RealEntry T s A (pre++rs) ⟨w,v.cost+c⟩:=by
  have aux : ∀ (t:State) (qs:List Raw) (w:State) (c:Int), RawTrace t qs w c →
      ∀ pre (v:Entry),v.state=t→RealEntry T s A pre v →
        RealEntry T s A (pre++qs.map Raw.r) ⟨w,v.cost+c⟩:=by
    intro t qs w c h
    induction h with
    | nil t=>
      intro pre v hv he
      cases v
      subst t
      simpa using he
    | cons hl htr ih=>
      intro pre v hv he
      cases v with
      | mk x p=>
        simp only at hv
        subst x
        have hpre:=append_real_step he hl
        have hh:=ih (pre++[_]) _ rfl hpre
        simpa [List.append_assoc,Int.add_assoc,AFSelection.Actual.out,AFSelection.Actual.cut] using hh
  rw [←hrows]
  exact aux _ _ _ _ hr pre v rfl he

theorem chain_batch_real {T:RootedTree} {s:Nat} {A:Holes} {pre rs:List Layer} {v:Entry}
    (he:RealEntry T s A pre v) (hr:∀ r∈rs,Ordinary r) (Y:Nat) (hY:Y≤rs.length):
    RealEntry T s A (pre++rs) ⟨batchOut v.state (rs.map Layer.realHole) Y,v.cost+batchCost v.state (rs.map Layer.realHole) Y⟩:=by
  obtain ⟨qs,hq,htr⟩:=chain_batch_trace v.state rs (real_entry_valid he) hr Y hY
  exact append_trace_real he htr hq

#print axioms ordinary_trace
#print axioms chain_batch_trace
#print axioms chain_batch_real
end AFOrdinaryPhysical
