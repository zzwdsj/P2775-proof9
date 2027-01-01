import AFParamReadyCap
namespace AFParamCorridor
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged
open AFSparse AFSparseSource AFSparseKernel AFPhysicalCorridor AFOrdinaryPhysical AFKernelBridge AFSparseCorridor
open AFMainLocal AFPrice AFPricePhysical
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem optimum_forward {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (pre rs tail:List Layer) (shape:pre++rs++tail=Scan.rows T W.robot W.holes)
    (fs:List Lab) (C P B:Nat) (R:Int)
    (hc:OptimalCappedBudget.cap G W≤C) (opt:TeachingOptFilter.Opt T W B)
    (all:inputCap C P fs)
    (kernel:∀ q∈actualRuns (releaseCurves fs rs.length (H rs) (min C ((tail.map Scan.holes).sum)) (min C ((tail.map targets).sum)) (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release (min C ((tail.map Scan.holes).sum)) (min C ((tail.map targets).sum)) rs.length q))
    (hr:∀ r∈rs,Ordinary r)
    (next:(∃ r rt,tail=r::rt∧AFBridge.Station r)∨∃ r,tail=[r]∧r.terminal=true)
    {v:Lab} (hv:v∈fs) (real:RealEntry T W.robot W.holes pre (asEntry v)) {c:Int}
    (run:GreedyRun v.v (rs++tail) c) (bound:v.c+c+T.dep W.robot≤(B:Int)):
    ∃ w∈corridorAfter fs rs.length (H rs) (min C ((tail.map Scan.holes).sum)) (min C ((tail.map targets).sum))
        (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R),
      ∃ d,GreedyRun w.v tail d∧w.c+d≤v.c+c:=by
  obtain ⟨y,hy,d,hcost,run'⟩:=(greedy_chain_batch_iff rs tail hr v.v (all.1 v hv) c).1 ⟨c,Int.le_refl _,run⟩
  have he:=full_batch rs v (all.1 v hv) y
  have e:=congrArg (fun (z:Lab)=>z.v) he
  change (full rs v y).v=batchOut v.v (hs rs) y at e
  change GreedyRun (batchOut v.v (hs rs) y) tail d at run'
  rw [←e] at run'
  have cost:(full rs v y).c+d≤v.c+c:=by
    rw [he];dsimp only
    change batchCost v.v (hs rs) y+d≤c at hcost
    omega
  have factual:RealEntry T W.robot W.holes (pre++rs) (asEntry (full rs v y)):=chain_send_real real hr y hy
  have b: (asEntry (full rs v y)).cost+d+T.dep W.robot≤(B:Int):=by
    change (full rs v y).c+d+T.dep W.robot≤(B:Int)
    omega
  have cap:=AFUniversalResult.real_entry_optimal_cap G vs ns va ha shape factual (greedy_sound run') b opt
  have hvf:=real_entry_valid factual
  change Valid (full rs v y).v at hvf
  have natural:=remainder_cap run'
  unfold OutCap key at natural
  have cp:OutCap (full rs v y) (min C ((tail.map Scan.holes).sum)) (min C ((tail.map targets).sum)):=by
    unfold OutCap key
    change (full rs v y).v.a.toNat+(full rs v y).v.l.toNat≤OptimalCappedBudget.cap G W ∧ (full rs v y).v.b.toNat≤OptimalCappedBudget.cap G W at cap
    unfold Valid at hvf
    simp only [Nat.min_def]
    split <;> split <;> omega
  rcases next with ⟨r,rt,rtEq,hs⟩|⟨r,rtEq,hs⟩
  · subst tail
    obtain ⟨w,wm,e,re,ec⟩:=corridor_after_cover rs fs _ _ C P R all (Nat.min_le_left _ _) (Nat.min_le_left _ _) kernel hv y hy cp hr r rt hs run'
    exact ⟨w,wm,e,re,by omega⟩
  · subst tail
    obtain ⟨w,wm,e,re,ec⟩:=corridor_terminal_cover rs fs _ _ C P R all (Nat.min_le_left _ _) (Nat.min_le_left _ _) kernel hv y hy cp r hs run'
    exact ⟨w,wm,e,re,by omega⟩

#print axioms optimum_forward
end AFParamCorridor

