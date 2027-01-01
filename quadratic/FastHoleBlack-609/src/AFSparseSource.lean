import AFSparse
namespace AFSparseSource
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open AFOrdinaryPhysical AFPhysicalCorridor AFSparse AFKernelBridge
abbrev Label:=P2775Temporal.AFBridge.Label

theorem cat_props (v:State) (h:Valid v):
   (categoryInt v.a v.l<5→categoryInt v.a v.l=categoryInt v.a v.l)∧
   (5≤categoryInt v.a v.l→Middle v):=by
  refine ⟨fun _=>rfl,?_⟩
  intro m
  unfold categoryInt at m
  have ha:=h.1
  have hl:=h.2.1
  unfold Middle
  repeat' first | omega | split at m

theorem debt_profile (r:Layer) (v:Label) (hv:Valid v.v) (hs:P2775Temporal.AFBridge.Station r)
    (z y:Int) (hz:(z,y)∈stationPairs) {holes tasks:Nat} {c:CurveRecord}
    (hc:stationDebtOne v r.realHole.toNat z y r.side.length holes tasks=some c)
    (x:Int) (hx:inDomain .debt holes tasks r.side.length c x):
    Profile .debt c x:=by
  have hr:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole <;> decide
  have f:=station_fields v r.realHole.toNat z y hv hr hz
  have dom:1≤x-c.shift∧x-c.shift≤r.side.length:=hx.2.2
  have raw:=debt_curve_step hv hs hz hc dom hx.2.1
  obtain ⟨p,leg,e,_⟩:=raw
  have vv:Valid (curveSend .debt (prefixFee r) c x).v:=by rw [e];exact out_valid leg
  rw [profile_state (pref:=prefixFee r)] at vv
  unfold stationDebtOne at hc
  dsimp only at hc
  split at hc
  · have eq:=Option.some.inj hc
    subst c
    have k:((stationA v z+stationL v z y).toNat:Int)=stationA v z+stationL v z y:=by omega
    dsimp only [Profile,curveSend] at ⊢ vv
    rw [k] at ⊢ vv
    rw [show stationA v z+stationL v z y-stationA v z=stationL v z y by omega] at ⊢ vv
    exact ⟨(cat_props _ vv).1,(cat_props _ vv).2,vv⟩
  · contradiction

theorem extra_profile (r:Layer) (v:Label) (hv:Valid v.v) (hs:P2775Temporal.AFBridge.Station r)
    (z y:Int) (hz:(z,y)∈stationPairs) {holes tasks:Nat} {c:CurveRecord}
    (hc:stationExtraOne v r.realHole.toNat z y r.side.length tasks=some c)
    (x:Int) (hx:inDomain .extra holes tasks r.side.length c x):
    Profile .extra c x:=by
  have hr:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole <;> decide
  have f:=station_fields v r.realHole.toNat z y hv hr hz
  have dom:1≤x-c.shift∧x-c.shift≤r.side.length:=hx.2.2
  have raw:=extra_curve_step (holes:=holes) hv hs hz hc dom hx.1
  obtain ⟨p,leg,e,_⟩:=raw
  have vv:Valid (curveSend .extra (prefixFee r) c x).v:=by rw [e];exact out_valid leg
  rw [profile_state (pref:=prefixFee r)] at vv
  unfold stationExtraOne at hc
  dsimp only at hc
  split at hc
  · have eq:=Option.some.inj hc
    subst c
    have k:((stationK v z y+stationInc v z).toNat:Int)=stationK v z y+stationInc v z:=by unfold stationK;omega
    have hlow:((stationK v z y+stationInc v z).toNat:Int)+2≤x:=hx.1
    have aa:2≤x-stationL v z y:=by
      have inc:=f.2.2.2.2.1
      have aa:=f.1
      unfold stationK at k hlow
      omega
    dsimp only [Profile,curveSend] at ⊢ vv
    refine ⟨?_,?_,vv⟩
    · intro low
      change (min 5 (2+stationL v z y)).toNat=categoryInt (x+-stationL v z y) (- -stationL v z y)
      unfold categoryInt
      rw [if_neg (by omega : ¬x + -stationL v z y≤1)]
      rw [Int.neg_neg]
      repeat' first | omega | split
    · intro high
      change 2≤x+-stationL v z y∧3≤- -stationL v z y
      rw [Int.neg_neg]
      repeat' first | omega | split
  · contradiction

theorem release_profile (rs:List Layer) (v:Label) (hv:Valid v.v)
    {holes tasks:Nat} {c:CurveRecord}
    (hc:releaseCurveOne v rs.length (H rs) holes tasks (chainFee rs v)=some c)
    (x:Int) (hx:inDomain .release holes tasks rs.length c x):
     Profile .release c x:=by
  have f:=corridor_fields v rs.length (H rs) hv
  unfold releaseCurveOne at hc
  dsimp only at hc
  split at hc
  · rename_i hcond
    have eq:=Option.some.inj hc
    subst c
    have hcast:((corridorC v rs.length (H rs)).toNat:Int)=corridorC v rs.length (H rs):=by omega
    have hl:=hv.2.1
    dsimp only [inDomain,groupOf,makeBatchGroup] at hx
    dsimp only [Profile,curveSend]
    by_cases a: corridorA v rs.length (H rs)<2
    · simp only [a,if_true] at hx ⊢
      have hlow:0≤x-(corridorA v rs.length (H rs)+v.v.l):=by
        have e:=hx.2.2.1
        omega
      have lock:0≤x-corridorA v rs.length (H rs):=by omega
      have valid:Valid ⟨corridorA v rs.length (H rs),x-corridorA v rs.length (H rs),((corridorC v rs.length (H rs)).toNat:Int)⟩:=by
        exact ⟨f.2.2.2.1,lock,by change 0≤((corridorC v rs.length (H rs)).toNat:Int);omega⟩
      refine ⟨?_,?_,valid⟩
      · intro _
        unfold categoryInt
        rw [if_pos (by omega)]
      · intro h
        omega
    · simp only [a,if_false] at hx ⊢
      have hallow:=hx.2.2.1
      change max 0 (((5+corridorFirst v rs.length (H rs):Nat):Int)-5)≤x-(corridorA v rs.length (H rs)+v.v.l) at hallow
      rw [show max 0 (((5+corridorFirst v rs.length (H rs):Nat):Int)-5)=(corridorFirst v rs.length (H rs):Int) by omega] at hallow
      have hfirst:corridorFirst v rs.length (H rs)≤rs.length:=hcond.2.2
      have hlarge:¬rs.length≤7:=by
        intro h
        simp [corridorFirst,h] at hfirst
        omega
      have first:corridorFirst v rs.length (H rs)=(max 0 (3-v.v.l)).toNat:=by simp [corridorFirst,hlarge,a]
      have firstcast:(corridorFirst v rs.length (H rs):Int)=max 0 (3-v.v.l):=by rw [first];omega
      have lock:3≤x-corridorA v rs.length (H rs):=by rw [firstcast] at hallow;omega
      have valid:Valid ⟨corridorA v rs.length (H rs),x-corridorA v rs.length (H rs),((corridorC v rs.length (H rs)).toNat:Int)⟩:=by
        exact ⟨f.2.2.2.1,by change 0≤x-corridorA v rs.length (H rs);omega,by change 0≤((corridorC v rs.length (H rs)).toNat:Int);omega⟩
      refine ⟨by omega,?_ ,valid⟩
      intro _
      exact ⟨by change 2≤corridorA v rs.length (H rs);omega,lock⟩
  · contradiction
#print axioms debt_profile
#print axioms extra_profile
#print axioms release_profile
theorem debt_profiles (r:Layer) (fs:List Label) (holes tasks:Nat)
    (hs:P2775Temporal.AFBridge.Station r) (hv:∀ v∈fs,Valid v.v):
    ∀ c∈stationDebtCurves fs r.realHole.toNat r.side.length holes tasks,
      ∀ x,inDomain .debt holes tasks r.side.length c x→Profile .debt c x:=by
  intro c hc x hx
  obtain ⟨v,vm,z,y,hy,he⟩:=debt_source_witness fs r.realHole.toNat r.side.length holes tasks c hc
  exact debt_profile r v (hv v vm) hs z y hy he x hx

theorem extra_profiles (r:Layer) (fs:List Label) (holes tasks:Nat)
    (hs:P2775Temporal.AFBridge.Station r) (hv:∀ v∈fs,Valid v.v):
    ∀ c∈stationExtraCurves fs r.realHole.toNat r.side.length tasks,
      ∀ x,inDomain .extra holes tasks r.side.length c x→Profile .extra c x:=by
  intro c hc x hx
  obtain ⟨v,vm,z,y,hy,he⟩:=extra_source_witness fs r.realHole.toNat r.side.length tasks c hc
  exact extra_profile r v (hv v vm) hs z y hy he x hx

theorem release_profiles (rs:List Layer) (fs:List Label) (holes tasks:Nat)
    (hv:∀ v∈fs,Valid v.v):
    ∀ c∈releaseCurves fs rs.length (H rs) holes tasks (chainFee rs),
      ∀ x,inDomain .release holes tasks rs.length c x→Profile .release c x:=by
  intro c hc x hx
  obtain ⟨v,vm,he⟩:=List.mem_filterMap.mp hc
  exact release_profile rs v (hv v vm) he x hx
#print axioms debt_profiles
#print axioms extra_profiles
#print axioms release_profiles
def fullLabel (v:Label) (h z y m:Int) (pref:Int→Int):Label:=
  let spend:=AFStation.greedyI v.v.a v.v.b h z m
  let L:=stationL v z y
  let B:=v.v.b+(1+z)-spend-h-m
  let A:=v.v.a-spend+z*v.v.l+max 0 (-B)
  let C:=max B 0
  ⟨⟨A,L,C⟩,AFStation.costI v.c (pref m) z y spend m+A+L+C⟩

theorem exact_full (v:Label) (h z y m:Int) (J holes tasks:Nat) (pref:Int→Int)
    (hm:0≤m∧m≤J)
    (hc:key (fullLabel v h z y m pref).v≤tasks∧(fullLabel v h z y m pref).v.b≤holes):
    stationExactOne v h z y m J holes tasks pref=some (fullLabel v h z y m pref):=by
  unfold stationExactOne
  rw [if_neg (by omega)]
  have spend:min v.v.a (1+z-(if z=1∧m≠0∧v.v.b<h+m then 1 else 0))=AFStation.greedyI v.v.a v.v.b h z m:=by
    unfold AFStation.greedyI
    have e:m≠0↔0<m:=by omega
    simp [e]
  dsimp only
  rw [spend]
  have hcap:key (fullLabel v h z y m pref).v≤tasks∧(fullLabel v h z y m pref).v.b≤holes:=hc
  rw [←show (fullLabel v h z y m pref).v.a+(fullLabel v h z y m pref).v.l=key (fullLabel v h z y m pref).v from rfl] at hcap
  change (if (fullLabel v h z y m pref).v.a+(fullLabel v h z y m pref).v.l≤(tasks:Int)∧
    (fullLabel v h z y m pref).v.b≤(holes:Int) then _ else none)=_
  rw [if_pos hcap]
  unfold fullLabel AFStation.costI stationFee
  dsimp only
  by_cases zero:m=0
  · simp [zero]
    try simp only [Label.mk.injEq]
    repeat' first | omega | constructor | split
  · have pos:0<m:=by omega
    simp [zero,pos]
    try simp only [Label.mk.injEq]
    repeat' first | omega | constructor | split

theorem full_debt (v:Label) (h z y m:Int) (pref:Int→Int) (hv:Valid v.v)
    (hh:0≤h∧h≤1) (pair:(z,y)∈stationPairs) (hm:1≤m) (hr:m≤stationR v h z):
    let x:=m-stationR v h z
    let A:=stationA v z
    let K:=stationK v z y
    let C:CurveRecord:=⟨K.toNat,categoryInt A (stationL v z y),-(stationR v h z),
      stationFee v z y-2*(if z=1∧min v.v.a (1+z)<2 then 1 else 0),A⟩
    fullLabel v h z y m pref=curveSend .debt pref C x:=by
  obtain ⟨hz,hyl,hyh⟩:=station_pair_valid z y pair
  have spend:=AFStation.debt_spend v.v.a v.v.b h z m hv.1 hh hz hm (by exact hr)
  unfold AFStation.x0 at spend
  have f:=station_fields v h z y hv hh pair
  have k:(stationK v z y).toNat=(stationA v z+stationL v z y).toNat:=rfl
  have cast:((stationK v z y).toNat:Int)=stationK v z y:=by unfold stationK;omega
  dsimp only
  unfold fullLabel curveSend
  dsimp only
  rw [spend]
  rw [cast]
  have rhs: m-stationR v h z- -stationR v h z=m:=by omega
  rw [rhs]
  have hb:v.v.b+(1+z)-min v.v.a (1+z)-h-m≥0:=by unfold stationR at hr;omega
  have hbNeg:-(v.v.b+(1+z)-min v.v.a (1+z)-h-m)≤0:=by omega
  rw [Int.max_eq_left hbNeg,Int.max_eq_left hb]
  unfold stationK stationA stationFee AFStation.costI stationR
  try dsimp only
  have hm':0<m:=by omega
  simp [hm']
  try simp only [Label.mk.injEq,State.mk.injEq]
  repeat' first | omega | constructor | split

theorem full_extra (v:Label) (h z y m:Int) (pref:Int→Int) (hv:Valid v.v)
    (hh:0≤h∧h≤1) (pair:(z,y)∈stationPairs)
    (hm:1≤m) (hr:stationR v h z+stationInc v z+2≤m):
    let R:=stationR v h z+stationInc v z
    let K:=stationK v z y+stationInc v z
    let L:=stationL v z y
    let x:=K+m-R
    let C:CurveRecord:=⟨K.toNat,(min 5 (2+L)).toNat,K-R,
      stationFee v z y-2*(if z=1∧(if stationInc v z=1 then 1 else min v.v.a (1+z))<2 then 1 else 0),-L⟩
    fullLabel v h z y m pref=curveSend .extra pref C x:=by
  obtain ⟨hz,hyl,hyh⟩:=station_pair_valid z y pair
  have f:=station_fields v h z y hv hh pair
  have hr0:stationR v h z<m:=by have :=f.2.2.2.2.1;omega
  have spend:=AFStation.after_debt_spend v.v.a v.v.b h z m hv.1 hz hm (by exact hr0)
  change AFStation.greedyI v.v.a v.v.b h z m=AFStation.xb v.v.a z at spend
  have xb:AFStation.xb v.v.a z=min v.v.a (1+z)-stationInc v z:=rfl
  rw [xb] at spend
  have spent:min v.v.a (1+z)-stationInc v z=(if stationInc v z=1 then 1 else min v.v.a (1+z)):=by
    unfold stationInc
    split
    · rename_i h
      have e:min v.v.a (1+z)=2:=by omega
      simp [e]
    · simp
  dsimp only
  unfold fullLabel curveSend
  rw [spend]
  dsimp only
  have req:(stationK v z y+stationInc v z+m-(stationR v h z+stationInc v z))-
      (stationK v z y+stationInc v z-(stationR v h z+stationInc v z))=m:=by omega
  rw [req]
  have hb:v.v.b+(1+z)-(min v.v.a (1+z)-stationInc v z)-h-m≤0:=by unfold stationR at hr;omega
  have hbNeg:0≤-(v.v.b+(1+z)-(min v.v.a (1+z)-stationInc v z)-h-m):=by omega
  rw [Int.max_eq_right hbNeg,Int.max_eq_right hb]
  unfold stationK stationA stationFee AFStation.costI stationR
  try dsimp only
  have hm':0<m:=by omega
  try simp [hm',←spent]
  try simp only [Label.mk.injEq,State.mk.injEq]
  repeat' first | omega | constructor | split

#print axioms exact_full
#print axioms full_debt
#print axioms full_extra
theorem full_represented (v:Label) (h z y m:Int) (J holes tasks:Nat) (pref:Int→Int)
    (hv:Valid v.v) (hh:0≤h∧h≤1) (pair:(z,y)∈stationPairs)
    (hm:0≤m∧m≤J)
    (hc:key (fullLabel v h z y m pref).v≤tasks∧(fullLabel v h z y m pref).v.b≤holes):
    (m∈stationExactRequests v h z J∧stationExactOne v h z y m J holes tasks pref=some (fullLabel v h z y m pref))∨
    (∃ c,stationDebtOne v h z y J holes tasks=some c∧
      ∃ x,inDomain .debt holes tasks J c x∧fullLabel v h z y m pref=curveSend .debt pref c x)∨
    (∃ c,stationExtraOne v h z y J tasks=some c∧
      ∃ x,inDomain .extra holes tasks J c x∧fullLabel v h z y m pref=curveSend .extra pref c x):=by
  have direct:=exact_full v h z y m J holes tasks pref hm hc
  by_cases small:J≤7
  · left
    refine ⟨?_,direct⟩
    unfold stationExactRequests
    rw [if_pos small]
    exact List.mem_map.mpr ⟨m.toNat,List.mem_range.mpr (by omega),by exact Int.toNat_of_nonneg hm.1⟩
  by_cases zero:m=0
  · left
    refine ⟨?_,direct⟩
    simp [stationExactRequests,small,zero]
  obtain ⟨hz,hyl,hyh⟩:=station_pair_valid z y pair
  have f:=station_fields v h z y hv hh pair
  have part:=AFStation.partition v.v.a v.v.b h z m hv.1 hv.2.2 hh hz (by omega)
  change m≤stationR v h z∨
     (z=1∧2≤v.v.a)∧m=stationR v h z+stationInc v z∧1≤stationR v h z+stationInc v z∨
     m=stationR v h z+stationInc v z+1∧0≤stationR v h z+stationInc v z∨
     stationR v h z+stationInc v z+2≤m at part
  rcases part with hd|hs|hs|he
  · right;left
    let A:=stationA v z
    let K:=stationK v z y
    let R:=stationR v h z
    let c:CurveRecord:=⟨K.toNat,categoryInt A (stationL v z y),-R,
       stationFee v z y-2*(if z=1∧min v.v.a (1+z)<2 then 1 else 0),A⟩
    let x:=m-R
    have eq:=full_debt v h z y m pref hv hh pair (by omega) hd
    change fullLabel v h z y m pref=curveSend .debt pref c x at eq
    have cast:(K.toNat:Int)=K:=by unfold K stationK;omega
    rw [eq] at hc
    change c.priority+((c.fixed:Int)-c.priority)≤(tasks:Int)∧-x≤(holes:Int) at hc
    have kn:K≤(tasks:Int):=by dsimp [c] at hc;omega
    have hR:R-J≤(holes:Int):=by dsimp [R,x] at *;omega
    have hc':stationDebtOne v h z y J holes tasks=some c:=by
      unfold stationDebtOne
      dsimp only
      rw [if_pos (show 7<J∧1≤R∧R-J≤(holes:Int)∧A+stationL v z y≤(tasks:Int) by
        dsimp [A,K,R,stationK] at *;omega)]
      rfl
    refine ⟨c,hc',x,?_,eq⟩
    change -(holes:Int)≤x∧x≤0∧1≤x-c.shift∧x-c.shift≤J
    dsimp [c,x,R]
    omega
  · left
    refine ⟨?_,direct⟩
    unfold stationExactRequests
    rw [if_neg small]
    have inc:stationInc v z=1:=by unfold stationInc;rw [if_pos hs.1]
    simp [inc,hs.2.1,hs.2.2]
    omega
  · left
    refine ⟨?_,direct⟩
    unfold stationExactRequests
    rw [if_neg small]
    simp [hs.1,hs.2]
  · right;right
    let R:=stationR v h z+stationInc v z
    let K:=stationK v z y+stationInc v z
    let L:=stationL v z y
    let c:CurveRecord:=⟨K.toNat,(min 5 (2+L)).toNat,K-R,
      stationFee v z y-2*(if z=1∧(if stationInc v z=1 then 1 else min v.v.a (1+z))<2 then 1 else 0),-L⟩
    let x:=K+m-R
    have eq:=full_extra v h z y m pref hv hh pair (by omega) he
    change fullLabel v h z y m pref=curveSend .extra pref c x at eq
    rw [eq] at hc
    change x+c.priority-c.priority≤(tasks:Int)∧(0:Int)≤(holes:Int) at hc
    have cast:(K.toNat:Int)=K:=by unfold K stationK;omega
    have low:K+2≤x:=by dsimp [x,R] at *;omega
    have cap:K+2≤(tasks:Int):=by omega
    have hc':stationExtraOne v h z y J tasks=some c:=by
      unfold stationExtraOne
      dsimp only
      rw [if_pos (show 7<J∧R+2≤(J:Int)∧K+2≤(tasks:Int) by dsimp [R] at he ⊢;omega)]
    refine ⟨c,hc',x,?_,eq⟩
    change (c.fixed:Int)+2≤x∧x≤tasks∧1≤x-c.shift∧x-c.shift≤J
    change (K.toNat:Int)+2≤x∧x≤tasks∧1≤x-(K-R)∧x-(K-R)≤J
    rw [cast]
    dsimp [x]
    omega
#print axioms full_represented
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut
theorem label_full (r:Layer) (v:Label) (p:Pick) (leg:LegalAF r v.v p (greedy r v.v p)):
    fullLabel v r.realHole.toNat p.stop p.y p.m (prefixFee r)=
      ⟨out r v.v p (greedy r v.v p),v.c+fee r p (greedy r v.v p)+cut (out r v.v p (greedy r v.v p))⟩:=by
  let x:=greedy r v.v p
  have hx:=AFStation.greedy_bridge r v.v p
  have ha:=AFStation.unlock_bridge r v.v p leg.bit x
  have hl:=AFStation.lock_bridge r v.v p leg.bit x
  have hfee:=AFStation.fee_bridge r v.v p x v.c leg
  have hbal:balance r v.v p x=-(v.v.b+(1+(p.stop:Int))-x-r.realHole.toNat-p.m):=by unfold balance;omega
  rw [hbal] at ha
  have hb:(out r v.v p x).b=max (v.v.b+(1+(p.stop:Int))-x-r.realHole.toNat-p.m) 0:=by
    change max 0 (-balance r v.v p x)=_
    rw [hbal];omega
  unfold fullLabel
  dsimp only
  rw [←hx]
  have hx':greedy r v.v p=x:=rfl
  rw [hx']
  have e:(⟨v.v.a-x+(p.stop:Int)*v.v.l+max 0 (-(v.v.b+(1+(p.stop:Int))-x-r.realHole.toNat-p.m)),
    stationL v p.stop p.y,max (v.v.b+(1+(p.stop:Int))-x-r.realHole.toNat-p.m) 0⟩:State)=out r v.v p x:=by
    apply AFStation.state_ext
    · rw [ha]
    · simpa [stationL,AFStation.lock] using hl.symm
    · exact hb.symm
  rw [←e]
  have hf:v.c+(fee r p x:Int)=AFStation.costI v.c (prefixFee r p.m) p.stop p.y x p.m:=by
    simpa [prefixFee] using hfee
  rw [hf]
  simp only [Label.mk.injEq]
  refine ⟨True.intro,?_⟩
  change _=AFStation.costI v.c (prefixFee r p.m) p.stop p.y x p.m+
    (v.v.a-x+(p.stop:Int)*v.v.l+max 0 (-(v.v.b+(1+(p.stop:Int))-x-r.realHole.toNat-p.m))+
    stationL v p.stop p.y+max (v.v.b+(1+(p.stop:Int))-x-r.realHole.toNat-p.m) 0)
  omega

theorem legal_pair (r:Layer) (v:State) (p:Pick) (leg:LegalAF r v p (greedy r v p)):
    ((p.stop:Int),(p.y:Int))∈stationPairs:=by
  have a:=leg.bit
  have b:=leg.release
  simp [stationPairs]
  omega
#print axioms label_full
#print axioms legal_pair
def OutCap (w:Label) (holes tasks:Nat):Prop:=key w.v≤tasks∧w.v.b≤holes
def Replace (w v:Label):Prop:=
  (Dom w.v v.v∧w.c≤v.c)∨
  (Middle w.v∧Middle v.v∧key w.v=key v.v∧w.v.b=v.v.b∧w.c+4≤v.c)

structure StationKernels (r:Layer) (fs:List Label) (holes tasks:Nat) (R:Int):Prop where
  debt:∀ q∈actualRuns (stationDebtCurves fs r.realHole.toNat r.side.length holes tasks),
    RowKernel (prefixFee r) R q (makeBatchGroup .debt holes tasks r.side.length q)
  extra:∀ q∈actualRuns (stationExtraCurves fs r.realHole.toNat r.side.length tasks),
    RowKernel (prefixFee r) R q (makeBatchGroup .extra holes tasks r.side.length q)

theorem station_sparse_raw_cover (r:Layer) (fs:List Label) (holes tasks n P:Nat) (R:Int)
    (all:inputCap n P fs) (hs:P2775Temporal.AFBridge.Station r) (hn:holes≤n) (ht:tasks≤n)
    (kernels:StationKernels r fs holes tasks R)
    {v w:Label} (hv:v∈fs) (step:StepLabel r v w) (cap:OutCap w holes tasks):
    ∃ u∈stationRaw fs r.realHole.toNat r.side.length holes tasks (prefixFee r) (actual (prefixFee r) R),Replace u w:=by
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
    change w.v=out r v.v p (greedy r v.v p) at ew
    change w.c=v.c+fee r p (greedy r v.v p)+cut w.v at ec
    rw [←ew,←ec]
  have cap':OutCap (fullLabel v h z y m (prefixFee r)) holes tasks:=by rwa [ew']
  have dc:=debt_input_facts fs h r.side.length holes tasks n P all h0 ht
  have ecap:=extra_input_facts fs h r.side.length tasks n P all h0 ht
  have dc':curveCap n (stationDebtCurves fs h r.side.length holes tasks):=fun c cm=>⟨(dc c cm).1,(dc c cm).2.1⟩
  have ec':curveCap n (stationExtraCurves fs h r.side.length tasks):=fun c cm=>⟨(ecap c cm).1,(ecap c cm).2.1⟩
  rcases full_represented v h z y m r.side.length holes tasks (prefixFee r) leg.valid h0 pair hm cap' with d|⟨c,hc,x,hx,eq⟩|⟨c,hc,x,hx,eq⟩
  · refine ⟨w,?_,.inl ⟨⟨Int.le_refl _,Int.le_refl _,rfl⟩,Int.le_refl _⟩⟩
    unfold stationRaw
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    left
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_flatMap.mpr ⟨(z,y),pair,List.mem_filterMap.mpr ⟨m,d.1,by rw [d.2,ew']⟩⟩⟩
  · have cm:c∈stationDebtCurves fs h r.side.length holes tasks:=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_filterMap.mpr ⟨(z,y),pair,hc⟩⟩
    obtain ⟨u,um,hcov⟩:=sparse_profile_cover (prefixFee r) R .debt holes tasks r.side.length n
      (stationDebtCurves fs h r.side.length holes tasks) dc' kernels.debt (debt_profiles r fs holes tasks hs all.1) c cm x hx
    have e:w=curveSend .debt (prefixFee r) c x:=ew'.symm.trans eq
    rw [←e] at hcov
    exact ⟨u,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr um))),hcov⟩
  · have cm:c∈stationExtraCurves fs h r.side.length tasks:=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_filterMap.mpr ⟨(z,y),pair,hc⟩⟩
    obtain ⟨u,um,hcov⟩:=sparse_profile_cover (prefixFee r) R .extra holes tasks r.side.length n
      (stationExtraCurves fs h r.side.length tasks) ec' kernels.extra (extra_profiles r fs holes tasks hs all.1) c cm x hx
    have e:w=curveSend .extra (prefixFee r) c x:=ew'.symm.trans eq
    rw [←e] at hcov
    exact ⟨u,List.mem_append.mpr (.inr um),hcov⟩
#print axioms station_sparse_raw_cover
open AFOrdinaryShort

theorem repair_middle {r:Layer} {p u v:Label} (hs:P2775Temporal.AFBridge.Station r)
    (step:StepLabel r p u) (mid:Middle u.v∧Middle v.v∧key u.v=key v.v∧u.v.b=v.v.b∧u.c+4≤v.c):
    ∃ w,StepLabel r p w∧w.v.l≤2∧key w.v=key v.v∧w.v.b=v.v.b∧Dom w.v v.v∧w.c≤v.c:=by
  obtain ⟨a,la,ev,ec⟩:=step
  have md:=mid.1
  rw [ev] at md
  obtain ⟨q,lq,eb,ek,el,ef⟩:=boundary_witness la hs md
  let w:=Label.mk (out r p.v q (greedy r p.v q))
    (p.c+(fee r q (greedy r p.v q):Int)+cut (out r p.v q (greedy r p.v q)))
  have k:key w.v=key v.v:=by
    change key (out r p.v q (greedy r p.v q))=key v.v
    rw [ek,←ev,mid.2.2.1]
  have b:w.v.b=v.v.b:=by
    change (out r p.v q (greedy r p.v q)).b=v.v.b
    rw [eb,←ev,mid.2.2.2.1]
  have dw:Dom w.v v.v:=by
    refine ⟨by omega,?_,?_⟩
    · change (out r p.v q (greedy r p.v q)).l≤v.v.l
      change (out r p.v q (greedy r p.v q)).l≤2 at el
      have :=mid.2.1.2
      omega
    · unfold P2775Temporal.AFBridge.net
      unfold key at k
      omega
  have hcut:cut w.v=cut u.v:=by unfold cut P2775Temporal.AFBridge.cut;unfold key at k; have :=mid.2.2.1;unfold key at this;omega
  have cf:w.c≤u.c+4:=by
    change p.c+(fee r q (greedy r p.v q):Int)+cut w.v≤u.c+4
    change u.c=p.c+(fee r a (greedy r p.v a):Int)+cut u.v at ec
    omega
  exact ⟨w,⟨q,lq,rfl,rfl⟩,el,k,b,dw,by omega⟩

theorem station_sparse_dominates (r:Layer) (fs:List Label) (holes tasks n P:Nat) (R:Int)
    (all:inputCap n P fs) (hs:P2775Temporal.AFBridge.Station r) (hn:holes≤n) (ht:tasks≤n)
    (kernels:StationKernels r fs holes tasks R)
    {v w:Label} (hv:v∈fs) (step:StepLabel r v w) (cap:OutCap w holes tasks):
    ∃ u∈stationAfter fs r.realHole.toNat r.side.length holes tasks (prefixFee r) (actual (prefixFee r) R),
      Dom u.v w.v∧u.c≤w.c:=by
  let raw:=stationRaw fs r.realHole.toNat r.side.length holes tasks (prefixFee r) (actual (prefixFee r) R)
  have hvalid:∀ u∈raw,Valid u.v:=by
    intro u um
    have hh:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole<;>decide
    exact (station_raw_good fs r.realHole.toNat r.side.length holes tasks n P (prefixFee r) (actual (prefixFee r) R) all hh ht hn u um).1
  have rawstep:∀ u∈raw,∃ p∈fs,StepLabel r p u:=
    station_raw_step_sound r fs holes tasks n P (actual (prefixFee r) R) all hs hn ht
  have first:∀ v∈fs,∀ w,StepLabel r v w→OutCap w holes tasks→∃ u∈raw,Replace u w:=
    fun v hv w h cap=>station_sparse_raw_cover r fs holes tasks n P R all hs hn ht kernels hv h cap
  have boundary (p:Label) (hp:p∈fs) (u v:Label) (step:StepLabel r p u) (mid:Middle u.v∧Middle v.v∧key u.v=key v.v∧u.v.b=v.v.b∧u.c+4≤v.c)
      (cap:OutCap v holes tasks):∃ z∈raw,Dom z.v v.v∧z.c≤v.c∧z.v.l≤2:=by
    obtain ⟨w,sw,wl,wk,wb,wd,wc⟩:=repair_middle hs step mid
    have cap':OutCap w holes tasks:=by unfold OutCap at *;omega
    obtain ⟨z,zm,rep⟩:=first p hp w sw cap'
    rcases rep with ⟨dom,fee⟩|m
    · exact ⟨z,zm,dom_trans dom wd,by omega,by have :=dom.2.1;omega⟩
    · have :=m.2.1.2
      omega
  obtain ⟨u,um,rep⟩:=first v hv w step cap
  have exist:∃ t∈raw,Dom t.v w.v∧t.c≤w.c:=by
    rcases rep with rep|mid
    · exact ⟨u,um,rep⟩
    · obtain ⟨p,hp,st⟩:=rawstep u um
      obtain ⟨z,zm,zd,zc,_⟩:=boundary p hp u w st mid cap
      exact ⟨z,zm,zd,zc⟩
  obtain ⟨t,tm,td,tc⟩:=exist
  obtain ⟨q,qm,qk,qbetter⟩:=compress_covered tm
  rcases slot_same_or_gap (hvalid q (compress_sound qm)) (hvalid t tm) qk qbetter with ⟨dom,fee⟩|⟨mid,mid',gap⟩
  · exact ⟨q,qm,dom_trans dom td,by omega⟩
  · obtain ⟨p,hp,st⟩:=rawstep q (compress_sound qm)
    have capT:OutCap t holes tasks:=by
      obtain ⟨debt,lock,net⟩:=td
      unfold P2775Temporal.AFBridge.net at net
      unfold OutCap key at *
      omega
    obtain ⟨z,zm,zd,zc,zl⟩:=boundary p hp q t st ⟨mid,mid',qk.1,qk.2.1,gap⟩ capT
    obtain ⟨y,ym,yk,yb⟩:=compress_covered zm
    obtain ⟨yd,yc⟩:=boundary_same (hvalid y (compress_sound ym)) (hvalid z zm) yk yb zl
    exact ⟨y,ym,dom_trans yd (dom_trans zd td),by omega⟩
#print axioms repair_middle
#print axioms station_sparse_dominates
end AFSparseSource
