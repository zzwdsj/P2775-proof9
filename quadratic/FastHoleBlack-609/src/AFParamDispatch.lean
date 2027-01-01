import AFParamStation
namespace AFParamDispatch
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

def unitDo (n:Nat) (cur:LayerUnit) (rest:List LayerUnit) (terminal:Layer) (fs:List Label) (R:Int):List Label:=
  AFParamStation.paramDo n cur.station cur.corridor (layerRows rest++[terminal]) fs R

structure UnitInputs (cur:LayerUnit) (rest:List LayerUnit) (terminal:Layer)
    (fs:List Label) (n P:Nat) (R limit:Int):Prop where
  all:inputCap n P fs
  real:∀ u∈cur::rest,u.real
  terminalTrue:terminal.terminal=true
  kernel:StationKernels cur.station fs (min n (midH cur.corridor (layerRows rest++[terminal]))) (min n (midT cur.corridor (layerRows rest++[terminal]))) R
  corrKernel:∀ q∈actualRuns (releaseCurves (stationDo cur.station fs (min n (midH cur.corridor (layerRows rest++[terminal]))) (min n (midT cur.corridor (layerRows rest++[terminal]))) R)
      cur.corridor.length (H cur.corridor) (min n (endH (layerRows rest++[terminal]))) (min n (endT (layerRows rest++[terminal]))) (chainFee cur.corridor)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release (min n (endH (layerRows rest++[terminal]))) (min n (endT (layerRows rest++[terminal]))) cur.corridor.length q)
  replace:∀ {v:Label},v∈fs→∀ {qs:List Raw} {w:State} {a b:Int},
    RawTrace v.v qs w a→AFShort.allGreedy v.v qs→qs.map Raw.r=cur.rows→
    Run w (layerRows rest++[terminal]) b→v.c+a+b≤limit→
    ∃ z∈unitDo n cur rest terminal fs R,∃ v',
      Valid v'.v∧Dom v'.v w∧Replace z v'∧key z.v=key v'.v∧z.v.b=v'.v.b∧v'.c≤v.c+a∧
      (∀ q r,qs=q::r→(cur.corridor.length:Int)≤(out q.r v.v q.p q.x).a→key z.v=key w∧z.v.b=w.b)

theorem unit_next {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R limit:Int}
    (ctx:UnitInputs cur rest terminal fs n P R limit):
    (∃ r rs,layerRows rest++[terminal]=r::rs∧P2775Temporal.AFBridge.Station r)∨
    ∃ r,layerRows rest++[terminal]=[r]∧r.terminal=true:=by
  cases rest with
  | nil=>exact .inr ⟨terminal,rfl,ctx.terminalTrue⟩
  | cons x xs=>exact .inl ⟨x.station,x.corridor++layerRows xs++[terminal],by simp [layerRows,LayerUnit.rows,List.append_assoc],unit_sta (ctx.real x (by simp))⟩

theorem unit_valid {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R limit:Int}
    (ctx:UnitInputs cur rest terminal fs n P R limit):
    ∀ w∈unitDo n cur rest terminal fs R,Valid w.v:=by
  let ts:=stationDo cur.station fs (min n (midH cur.corridor (layerRows rest++[terminal]))) (min n (midT cur.corridor (layerRows rest++[terminal]))) R
  have hh:0≤(cur.station.realHole.toNat:Int)∧(cur.station.realHole.toNat:Int)≤1:=by cases cur.station.realHole<;>decide
  have st:=station_after_cap fs cur.station.realHole.toNat cur.station.side.length
    (min n (midH cur.corridor (layerRows rest++[terminal]))) (min n (midT cur.corridor (layerRows rest++[terminal]))) n P
    (prefixFee cur.station) (actual (prefixFee cur.station) R) ctx.all hh (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  intro w wm
  unfold unitDo AFParamStation.paramDo at wm
  split at wm
  · exact st.2.1 w wm
  · exact (corridor_after_valid ts cur.corridor.length (H cur.corridor) (min n (endH (layerRows rest++[terminal]))) (min n (endT (layerRows rest++[terminal])))
      n (P+cur.station.side.length+3) (chainFee cur.corridor) AFPhysicalCorridor.tri (actual AFPhysicalCorridor.tri R)
      st.2 (H_len _) (Nat.min_le_left _ _) (Nat.min_le_left _ _)).2 w wm |>.1


theorem unit_trace_replace {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {n P:Nat} {R limit:Int}
    (ctx:UnitInputs cur rest terminal fs n P R limit) {v:Label} (hv:v∈fs)
    {qs:List Raw} {w:State} {a b:Int}
    (tr:RawTrace v.v qs w a) (gr:AFShort.allGreedy v.v qs) (rows:qs.map Raw.r=cur.rows)
    (post:Run w (layerRows rest++[terminal]) b) (bound:v.c+a+b≤limit):
    ∃ z∈unitDo n cur rest terminal fs R,∃ v',
      Valid v'.v∧Dom v'.v w∧Replace z v'∧key z.v=key v'.v∧z.v.b=v'.v.b∧v'.c≤v.c+a∧
      (∀ q r,qs=q::r→(cur.corridor.length:Int)≤(out q.r v.v q.p q.x).a→key z.v=key w∧z.v.b=w.b):=by
  exact ctx.replace hv tr gr rows post bound


#print axioms unit_next
#print axioms unit_valid
#print axioms unit_trace_replace
end AFParamDispatch

