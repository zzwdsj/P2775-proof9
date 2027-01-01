import AFSparseKernel
namespace AFSparseCorridor
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open AFSparse AFSparseSource AFSparseKernel AFPhysicalCorridor AFOrdinaryPhysical AFKernelBridge
abbrev Label:=P2775Temporal.AFBridge.Label

def full (rs:List Layer) (v:Label) (y:Nat):Label:=
   ⟨⟨corridorA v rs.length (H rs),v.v.l+y,corridorC v rs.length (H rs)⟩,chainFee rs v+AFPhysicalCorridor.tri y⟩
theorem full_batch (rs:List Layer) (v:Label) (hv:Valid v.v) (y:Nat):
    full rs v y=⟨batchOut v.v (hs rs) y,v.c+batchCost v.v (hs rs) y⟩:=by
  rw [chain_fields rs v hv y]
  simp [full,batchCost,AFPhysicalCorridor.tri,chainFee,Int.add_assoc]

theorem full_rep (rs:List Layer) (v:Label) (hv:Valid v.v) (holes tasks y:Nat)
    (hy:y≤rs.length) (cap:OutCap (full rs v y) holes tasks):
    full rs v y∈corridorDirectOne v rs.length (H rs) holes tasks (chainFee rs v)∨
    ∃ c,releaseCurveOne v rs.length (H rs) holes tasks (chainFee rs v)=some c∧
      ∃ x,inDomain .release holes tasks rs.length c x∧full rs v y=curveSend .release AFPhysicalCorridor.tri c x:=by
  have hcap: corridorA v rs.length (H rs)+v.v.l+y≤(tasks:Int)∧corridorC v rs.length (H rs)≤(holes:Int):=by unfold OutCap full key at cap;dsimp at cap;omega
  let d:=corridorFirst v rs.length (H rs)
  by_cases small:y<d
  · left
    unfold corridorDirectOne
    dsimp only
    rw [if_pos hcap.2]
    refine List.mem_filterMap.mpr ⟨y,List.mem_range.mpr (by dsimp [d] at small;omega),?_⟩
    rw [if_pos hcap.1,←tri_nat]
    rfl
  · right
    let a:=corridorA v rs.length (H rs)
    let b:=corridorC v rs.length (H rs)
    let x:=a+v.v.l+y
    let c:CurveRecord:=⟨b.toNat,if a<2 then a.toNat else 5+d,a+v.v.l,chainFee rs v,a⟩
    have fee:releaseCurveOne v rs.length (H rs) holes tasks (chainFee rs v)=some c:=by
      unfold releaseCurveOne
      dsimp only
      rw [if_pos (show b≤(holes:Int)∧a+v.v.l+(d:Int)≤(tasks:Int)∧d≤rs.length by
        dsimp [a,b,d] at *;omega)]
    have f:=corridor_fields v rs.length (H rs) hv
    have bnon:0≤b:=f.2.2.2.2
    have dom:inDomain .release holes tasks rs.length c x:=by
      change 0≤x∧x≤tasks∧max 0 ((c.tag:Int)-5)≤x-c.shift∧x-c.shift≤rs.length
      have non:0≤a:=f.2.2.2.1
      have nonl:=hv.2.1
      dsimp [x,c]
      split <;> omega
    refine ⟨c,fee,x,dom,?_⟩
    unfold full curveSend
    dsimp only [c,x]
    have expr:a+v.v.l+y-(a+v.v.l)=(y:Int):=by omega
    rw [expr,Int.toNat_of_nonneg bnon]
    change (⟨⟨a,v.v.l+y,b⟩,chainFee rs v+AFPhysicalCorridor.tri y⟩:Label)=
      ⟨⟨a,a+v.v.l+y-a,b⟩,chainFee rs v+AFPhysicalCorridor.tri y⟩
    simp only [Label.mk.injEq,State.mk.injEq]
    dsimp [a,b]
    exact ⟨⟨True.intro,by omega,True.intro⟩,True.intro⟩

theorem corridor_raw_cover (rs:List Layer) (fs:List Label) (holes tasks n P:Nat) (R:Int)
    (all:inputCap n P fs) (hn:holes≤n) (ht:tasks≤n)
    (kernel:∀ q∈actualRuns (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release holes tasks rs.length q))
    {v:Label} (hv:v∈fs) (y:Nat) (hy:y≤rs.length) (cap:OutCap (full rs v y) holes tasks):
    ∃ w∈corridorRaw fs rs.length (H rs) holes tasks (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R),
      Replace w (full rs v y):=by
  rcases full_rep rs v (all.1 v hv) holes tasks y hy cap with d|⟨c,he,x,hx,eq⟩
  · refine ⟨full rs v y,List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨v,hv,d⟩)),?_⟩
    exact .inl ⟨⟨Int.le_refl _,Int.le_refl _,rfl⟩,Int.le_refl _⟩
  · have cm:c∈releaseCurves fs rs.length (H rs) holes tasks (chainFee rs):=List.mem_filterMap.mpr ⟨v,hv,he⟩
    have facts:=release_curves_facts fs rs.length (H rs) holes tasks n P (chainFee rs) all (H_len rs) hn ht
    have ccap:curveCap n (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)):=fun q qm=>⟨(facts q qm).1,(facts q qm).2.1⟩
    obtain ⟨w,wm,rep⟩:=sparse_profile_cover AFPhysicalCorridor.tri R .release holes tasks rs.length n _
      ccap kernel (release_profiles rs fs holes tasks all.1) c cm x hx
    rw [←eq] at rep
    exact ⟨w,List.mem_append.mpr (.inr wm),rep⟩

theorem corridor_after_cover (rs:List Layer) (fs:List Label) (holes tasks n P:Nat) (R:Int)
    (all:inputCap n P fs) (hn:holes≤n) (ht:tasks≤n)
    (kernel:∀ q∈actualRuns (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release holes tasks rs.length q))
    {v:Label} (hv:v∈fs) (y:Nat) (hy:y≤rs.length) (cap:OutCap (full rs v y) holes tasks)
    (hr:∀ r∈rs,Ordinary r) (r:Layer) (tail:List Layer)
    (hs:P2775Temporal.AFBridge.Station r) {c:Int} (run:GreedyRun (full rs v y).v (r::tail) c):
    ∃ w∈corridorAfter fs rs.length (H rs) holes tasks (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R),
      ∃ c',GreedyRun w.v (r::tail) c'∧w.c+c'≤(full rs v y).c+c:=by
  let raw:=corridorRaw fs rs.length (H rs) holes tasks (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R)
  have valid:∀ w∈raw,Valid w.v:=fun w m=>(corridor_raw_valid fs rs.length (H rs) holes tasks n P _ _ _ all (H_len rs) ht hn w m).1
  obtain ⟨w,wm,rep⟩:=corridor_raw_cover rs fs holes tasks n P R all hn ht kernel hv y hy cap
  have ex:∃ d,GreedyRun w.v (r::tail) d∧w.c+d≤(full rs v y).c+c:=by
    rcases rep with ⟨dom,cost⟩|⟨mw,mv,k,b,cost⟩
    · obtain ⟨d,higher,h⟩:=greedy_complete (greedy_sound run) (valid w wm) dom
      exact ⟨d,h,by omega⟩
    · obtain ⟨d,dc,h⟩:=middle_replace (valid w wm) mw mv k b hs run
      exact ⟨d,h,by omega⟩
  obtain ⟨d,rd,dc⟩:=ex
  obtain ⟨z,zm,zk,zb⟩:=compress_covered wm
  obtain ⟨e,re,ec⟩:=slot_station (valid z (compress_sound zm)) (valid w wm) zk zb hs rd
  exact ⟨z,zm,e,re,by omega⟩
#print axioms full_rep
#print axioms corridor_raw_cover
#print axioms corridor_after_cover
theorem run_debt_capacity {v:State} {rs:List Layer} {c:Int} (h:P2775Temporal.AFBridge.Run v rs c):
    v.b≤(rs.map P2775Temporal.Scan.holes).sum:=by
  induction h with
  | nil done=>have b:=done.2.2; simp [b]
  | @cons v r p x rs n legal tail ih=>
    have hcap:=legal.capacity
    have hx:=legal.use
    change max 0 (-(balance r v p x))≤(rs.map P2775Temporal.Scan.holes).sum at ih
    have neg:-(balance r v p x)≤(rs.map P2775Temporal.Scan.holes).sum:=Int.le_trans (Int.le_max_right _ _) ih
    change v.b≤(↑(P2775Temporal.Scan.holes r+(rs.map P2775Temporal.Scan.holes).sum):Int)
    unfold balance P2775Temporal.Scan.holes at *
    omega

theorem remainder_cap {v:Label} {rs:List Layer} {c:Int} (h:GreedyRun v.v rs c):
    OutCap v (rs.map P2775Temporal.Scan.holes).sum (rs.map targets).sum:=
  ⟨AFZeroSmall.run_stock_capacity (greedy_sound h),run_debt_capacity (greedy_sound h)⟩

theorem corridor_terminal_cover (rs:List Layer) (fs:List Label) (holes tasks n P:Nat) (R:Int)
    (all:inputCap n P fs) (hn:holes≤n) (ht:tasks≤n)
    (kernel:∀ q∈actualRuns (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release holes tasks rs.length q))
    {v:Label} (hv:v∈fs) (y:Nat) (hy:y≤rs.length) (cap:OutCap (full rs v y) holes tasks)
    (r:Layer) (hs:r.terminal=true) {c:Int} (run:GreedyRun (full rs v y).v [r] c):
    ∃ w∈corridorAfter fs rs.length (H rs) holes tasks (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R),
      ∃ c',GreedyRun w.v [r] c'∧w.c+c'≤(full rs v y).c+c:=by
  let raw:=corridorRaw fs rs.length (H rs) holes tasks (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R)
  have valid:∀ w∈raw,Valid w.v:=fun w m=>(corridor_raw_valid fs rs.length (H rs) holes tasks n P _ _ _ all (H_len rs) ht hn w m).1
  obtain ⟨w,wm,rep⟩:=corridor_raw_cover rs fs holes tasks n P R all hn ht kernel hv y hy cap
  have ex:∃ d,GreedyRun w.v [r] d∧w.c+d≤(full rs v y).c+c:=by
    rcases rep with ⟨dom,cost⟩|⟨_,mid,_,_,_⟩
    · obtain ⟨d,higher,h⟩:=greedy_complete (greedy_sound run) (valid w wm) dom
      exact ⟨d,h,by omega⟩
    · have term:=(AFPhysicalTerminal.terminal_exact r (full rs v y).v hs c).1 (greedy_sound run)
      have lock:=term.1.2.1
      have ml:=mid.2
      omega
  obtain ⟨d,rd,dc⟩:=ex
  obtain ⟨z,zm,zk,zb⟩:=compress_covered wm
  obtain ⟨e,re,ec⟩:=slot_terminal (valid z (compress_sound zm)) (valid w wm) zk zb hs rd
  exact ⟨z,zm,e,re,by omega⟩

theorem corridor_optimum_forward (rs tail:List Layer) (fs:List Label) (n P:Nat) (R:Int)
    (all:inputCap n P fs)
    (holes tasks:Nat) (hholes:holes=(tail.map P2775Temporal.Scan.holes).sum) (htasks:tasks=(tail.map targets).sum)
    (hn:holes≤n) (ht:tasks≤n)
    (kernel:∀ q∈actualRuns (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release holes tasks rs.length q))
    (hr:∀ r∈rs,Ordinary r)
    (next:(∃ r rt,tail=r::rt∧P2775Temporal.AFBridge.Station r)∨∃ r,tail=[r]∧r.terminal=true)
    {v:Label} (hv:v∈fs) {c:Int} (run:GreedyRun v.v (rs++tail) c):
    ∃ w∈corridorAfter fs rs.length (H rs) holes tasks (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R),
      ∃ d,GreedyRun w.v tail d∧w.c+d≤v.c+c:=by
  obtain ⟨y,hy,d,hcost,run'⟩:=(greedy_chain_batch_iff rs tail hr v.v (all.1 v hv) c).1 ⟨c,Int.le_refl _,run⟩
  have he:=full_batch rs v (all.1 v hv) y
  have e:=congrArg (fun (z:Label)=>z.v) he
  change (full rs v y).v=batchOut v.v (hs rs) y at e
  change GreedyRun (batchOut v.v (hs rs) y) tail d at run'
  rw [←e] at run'
  -- batchOut and full fields are propositionally, not definitionally, equal.
  have cap:OutCap (full rs v y) holes tasks:=by rw [hholes,htasks];exact remainder_cap run'
  have cost:(full rs v y).c+d≤v.c+c:=by
    rw [he];dsimp only
    change batchCost v.v (hs rs) y+d≤c at hcost
    omega
  rcases next with ⟨r,rt,rtEq,hs⟩|⟨r,rtEq,hs⟩
  · subst tail
    obtain ⟨w,wm,e,re,ec⟩:=corridor_after_cover rs fs holes tasks n P R all hn ht kernel hv y hy cap hr r rt hs run'
    exact ⟨w,wm,e,re,by omega⟩
  · subst tail
    obtain ⟨w,wm,e,re,ec⟩:=corridor_terminal_cover rs fs holes tasks n P R all hn ht kernel hv y hy cap r hs run'
    exact ⟨w,wm,e,re,by omega⟩
#print axioms run_debt_capacity
#print axioms corridor_terminal_cover
#print axioms corridor_optimum_forward
end AFSparseCorridor
