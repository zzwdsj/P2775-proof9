import AFParamDispatch
namespace AFParamUnitSource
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

theorem make_context {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    {B n P:Nat} (opt:TeachingOptFilter.Opt T W B) (hc:OptimalCappedBudget.cap G W≤n)
    {pre:List Layer} {cur:LayerUnit} {rest:List LayerUnit} {terminal:Layer} {fs:List Label} {R:Int}
    (shape:pre++(cur.rows++layerRows rest++[terminal])=Scan.rows T W.robot W.holes)
    (all:inputCap n P fs) (real:∀ u∈cur::rest,u.real) (term:terminal.terminal=true)
    (physical:∀ v∈fs,RealEntry T W.robot W.holes pre (asEntry v))
    (kernel:StationKernels cur.station fs (min n (midH cur.corridor (layerRows rest++[terminal]))) (min n (midT cur.corridor (layerRows rest++[terminal]))) R)
    (corrKernel:∀ q∈actualRuns (releaseCurves (stationDo cur.station fs (min n (midH cur.corridor (layerRows rest++[terminal]))) (min n (midT cur.corridor (layerRows rest++[terminal]))) R)
      cur.corridor.length (H cur.corridor) (min n (endH (layerRows rest++[terminal]))) (min n (endT (layerRows rest++[terminal]))) (chainFee cur.corridor)),
      RowKernel AFPhysicalCorridor.tri R q (makeBatchGroup .release (min n (endH (layerRows rest++[terminal]))) (min n (endT (layerRows rest++[terminal]))) cur.corridor.length q)) :
    AFParamDispatch.UnitInputs cur rest terminal fs n P R ((B:Int)-T.dep W.robot):=by
  refine ⟨all,real,term,kernel,corrKernel,?_⟩
  intro v hv qs w a b tr gr rows post bound
  cases qs with
  | nil=>simp [LayerUnit.rows] at rows
  | cons q qs=>
    have e:q.r=cur.station:=(List.cons.inj rows).1
    have eq:qs.map Raw.r=cur.corridor:=(List.cons.inj rows).2
    cases tr with
    | @cons _ _ _ _ x legal restTr=>
      have hx:q.x=greedy q.r v.v q.p:=gr.1
      have shp:pre++[cur.station]++cur.corridor++(layerRows rest++[terminal])=Scan.rows T W.robot W.holes:=by
        simpa [LayerUnit.rows,List.append_assoc] using shape
      obtain ⟨z,zm,v',vv,dom,rep,k,b,cost,extra⟩:=AFParamStation.ordinary_trace_cover G vs ns va ha B opt pre cur.station cur.corridor
        (layerRows rest++[terminal]) fs n P R hc shp all (unit_sta (real cur (by simp)))
        kernel corrKernel (unit_ord (real cur (by simp))) hv e eq legal hx
        (u:=out q.r v.v q.p q.x) rfl (a:=((fee q.r q.p q.x:Int)+cut (out q.r v.v q.p q.x))) rfl restTr gr.2 post physical (by
          change v.c+((fee q.r q.p q.x:Int)+cut (out q.r v.v q.p q.x))+x+b+T.dep W.robot≤(B:Int)
          change v.c+((fee q.r q.p q.x:Int)+cut (out q.r v.v q.p q.x)+x)+b≤(B:Int)-T.dep W.robot at bound
          omega)
      refine ⟨z,zm,v',vv,dom,rep,k,b,?_,?_⟩
      · change _≤v.c+((fee q.r q.p q.x:Int)+cut (out q.r v.v q.p q.x)+x)
        omega
      intro q' qs' h ha
      have qe:=List.cons.inj h
      rw [←qe.1] at ha
      exact extra ha

#print axioms make_context
end AFParamUnitSource

