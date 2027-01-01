import AFSparseCorridor
namespace AFOrdinaryComplete
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFMainLocal AFSparse AFSparseSource AFPhysicalCorridor AFOrdinaryPhysical AFSparseCorridor AFKernelBridge
abbrev Label:=P2775Temporal.AFBridge.Label
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut
def midH (rs tail:List Layer):Nat:=((rs++tail).map Scan.holes).sum
def midT (rs tail:List Layer):Nat:=((rs++tail).map targets).sum
def endH (tail:List Layer):Nat:=(tail.map Scan.holes).sum
def endT (tail:List Layer):Nat:=(tail.map targets).sum

def stationDo (r:Layer) (fs:List Label) (a b:Nat) (R:Int):List Label:=
  stationAfter fs r.realHole.toNat r.side.length a b (prefixFee r) (actual (prefixFee r) R)
def chainDo (rs:List Layer) (fs:List Label) (a b:Nat) (R:Int):List Label:=
  corridorAfter fs rs.length (H rs) a b (chainFee rs) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R)
def ordinaryDo (r:Layer) (rs tail:List Layer) (fs:List Label) (R:Int):List Label:=
  let ts:=stationDo r fs (midH rs tail) (midT rs tail) R
  if rs.isEmpty then ts else chainDo rs ts (endH tail) (endT tail) R

theorem station_optimum (r:Layer) (tail:List Layer) (fs:List Label) (n P:Nat) (R:Int)
    (all:inputCap n P fs) (sta:P2775Temporal.AFBridge.Station r)
    (hn:endH tail≤n) (ht:endT tail≤n)
    (kernel:StationKernels r fs (endH tail) (endT tail) R)
    {v:Label} (hv:v∈fs) {c:Int} (run:GreedyRun v.v (r::tail) c):
    ∃ w∈stationDo r fs (endH tail) (endT tail) R,
      ∃ d,GreedyRun w.v tail d∧w.c+d≤v.c+c:=by
  cases run with
  | @cons t r p rs c legal rest=>
    let u:Label:=⟨out r v.v p (greedy r v.v p),v.c+(fee r p (greedy r v.v p):Int)+cut (out r v.v p (greedy r v.v p))⟩
    have st:StepLabel r v u:=⟨p,legal,rfl,rfl⟩
    have rest':GreedyRun u.v tail c:=rest
    have cap:OutCap u (endH tail) (endT tail):=remainder_cap rest'
    obtain ⟨w,wm,dom,fc⟩:=station_sparse_dominates r fs (endH tail) (endT tail) n P R all sta hn ht kernel hv st cap
    have hh:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole<;>decide
    have valid:Valid w.v:=(station_after_cap fs r.realHole.toNat r.side.length (endH tail) (endT tail) n P
      (prefixFee r) (actual (prefixFee r) R) all hh ht hn).2.1 w wm
    obtain ⟨d,dc,run'⟩:=greedy_complete (greedy_sound rest') valid dom
    refine ⟨w,wm,d,run',?_⟩
    change w.c≤v.c+(fee r p (greedy r v.v p):Int)+P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r v.v p (greedy r v.v p)) at fc
    omega

theorem ordinary_optimum (r:Layer) (rs tail:List Layer) (fs:List Label) (n P:Nat) (R:Int)
    (all:inputCap n P fs) (sta:P2775Temporal.AFBridge.Station r)
    (mh:midH rs tail≤n) (mt:midT rs tail≤n) (eh:endH tail≤n) (et:endT tail≤n)
    (kernel:StationKernels r fs (midH rs tail) (midT rs tail) R)
    (corrKernel:∀ q∈actualRuns (releaseCurves (stationDo r fs (midH rs tail) (midT rs tail) R) rs.length (H rs) (endH tail) (endT tail) (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release (endH tail) (endT tail) rs.length q))
    (hr:∀ r∈rs,Ordinary r)
    (next:(∃ r rt,tail=r::rt∧P2775Temporal.AFBridge.Station r)∨∃ r,tail=[r]∧r.terminal=true)
    {v:Label} (hv:v∈fs) {c:Int} (run:GreedyRun v.v (r::(rs++tail)) c):
    ∃ w∈ordinaryDo r rs tail fs R,∃ d,GreedyRun w.v tail d∧w.c+d≤v.c+c:=by
  obtain ⟨t,tm,e,run',cost⟩:=station_optimum r (rs++tail) fs n P R all sta mh mt kernel hv run
  by_cases empty:rs=[]
  · subst rs
    exact ⟨t,by simpa [ordinaryDo] using tm,e,run',cost⟩
  · have hh:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole<;>decide
    let ts:=stationDo r fs (midH rs tail) (midT rs tail) R
    have hcap:inputCap n (P+r.side.length+3) ts:=(station_after_cap fs r.realHole.toNat r.side.length
      (midH rs tail) (midT rs tail) n P (prefixFee r) (actual (prefixFee r) R) all hh mt mh).2
    obtain ⟨w,wm,d,rg,dc⟩:=corridor_optimum_forward rs tail ts n (P+r.side.length+3) R hcap
      (endH tail) (endT tail) rfl rfl eh et corrKernel hr next tm run'
    have ne:rs.isEmpty=false:=by cases rs<;>simp_all
    have wm':w∈ordinaryDo r rs tail fs R:=by simpa [ordinaryDo,ne,chainDo,ts] using wm
    exact ⟨w,wm',d,rg,by omega⟩
#print axioms station_optimum
#print axioms ordinary_optimum
theorem ordinary_real {T:RootedTree} {s:Nat} {A:Holes} {pre:List Layer}
    (r:Layer) (rs tail:List Layer) (fs:List Label) (n P:Nat) (R:Int)
    (all:inputCap n P fs) (sta:P2775Temporal.AFBridge.Station r)
    (mh:midH rs tail≤n) (mt:midT rs tail≤n) (eh:endH tail≤n) (et:endT tail≤n)
    (hr:∀ r∈rs,Ordinary r) (real:∀ v∈fs,RealEntry T s A pre (asEntry v)):
    ∀ w∈ordinaryDo r rs tail fs R,RealEntry T s A (pre++(r::rs)) (asEntry w):=by
  let ts:=stationDo r fs (midH rs tail) (midT rs tail) R
  have sr:∀ u∈ts,RealEntry T s A (pre++[r]) (asEntry u):=
    station_after_real r fs (midH rs tail) (midT rs tail) n P
      (actual (prefixFee r) R) all sta mh mt real
  intro w wm
  by_cases empty:rs=[]
  · subst rs
    exact sr w (by simpa [ordinaryDo] using wm)
  · have hh:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole<;>decide
    have hcap:inputCap n (P+r.side.length+3) ts:=(station_after_cap fs r.realHole.toNat r.side.length
      (midH rs tail) (midT rs tail) n P (prefixFee r) (actual (prefixFee r) R) all hh mt mh).2
    have ne:rs.isEmpty=false:=by cases rs<;>simp_all
    have wm':w∈chainDo rs ts (endH tail) (endT tail) R:=by simpa [ordinaryDo,ne,ts] using wm
    have h:=corridor_after_real ts (endH tail) (endT tail) n (P+r.side.length+3) (actual AFPhysicalCorridor.tri R) hcap eh et hr sr w wm'
    simpa [List.append_assoc] using h
#print axioms ordinary_real
end AFOrdinaryComplete
