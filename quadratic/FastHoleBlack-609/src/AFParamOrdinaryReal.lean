import AFParamOrdinaryCover
namespace AFParamOrdinaryReal
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFMain AFProgress AFMainLocal AFPrice AFPricePhysical
open AFZeroSmall (LayerUnit layerRows beforeAt)
open AFReadyDispatch AFPhysicalBatch AFStageReady AFStageGeometry AFStageHighCover AFStageOrdinaryCover
open AFPhysicalCorridor AFOrdinaryPhysical AFOrdinaryComplete AFSparse AFSparseSource AFKernelBridge
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem unit_real {T:RootedTree} {s:Nat} {A:Holes} {L:AFSourceLayout.Layout}
    {i:Nat} (hi:i<L.units.length) {fs:List Lab} {n P:Nat} {R limit:Int}
    (ctx:AFParamDispatch.UnitInputs L.units[i] (L.units.drop (i+1)) L.terminal fs n P R limit)
    (real:∀ v∈fs,RealEntry T s A (beforeAt L.leading L.units i) (asEntry v)):
    ∀ z∈AFParamDispatch.unitDo n L.units[i] (L.units.drop (i+1)) L.terminal fs R,
      RealEntry T s A (beforeAt L.leading L.units (i+1)) (asEntry z):=by
  let u:=L.units[i]
  let rest:=L.units.drop (i+1)
  let tail:=layerRows rest++[L.terminal]
  let st:=stationDo u.station fs (min n (midH u.corridor tail)) (min n (midT u.corridor tail)) R
  have ureal:=ctx.real u (List.mem_cons_self ..)
  have sb:=station_after_real (pre:=beforeAt L.leading L.units i) u.station fs
    (min n (midH u.corridor tail)) (min n (midT u.corridor tail)) n P (actual (prefixFee u.station) R)
    ctx.all (unit_sta ureal) (Nat.min_le_left _ _) (Nat.min_le_left _ _) real
  have hh:0≤(u.station.realHole.toNat:Int)∧(u.station.realHole.toNat:Int)≤1:=by cases u.station.realHole<;>decide
  have cap:=station_after_cap fs u.station.realHole.toNat u.station.side.length
    (min n (midH u.corridor tail)) (min n (midT u.corridor tail)) n P
    (prefixFee u.station) (actual (prefixFee u.station) R) ctx.all hh (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  intro z zm
  rw [←actual_unit_prefix L i hi]
  change RealEntry T s A (beforeAt L.leading L.units i++([u.station]++u.corridor)) (asEntry z)
  rw [←List.append_assoc]
  change z∈AFParamStation.paramDo n u.station u.corridor tail fs R at zm
  unfold AFParamStation.paramDo at zm
  by_cases empty:u.corridor=[]
  · simp [empty] at zm
    rw [empty,List.append_nil]
    exact sb z (by simpa [empty,stationDo] using zm)
  · have emp:u.corridor.isEmpty=false:=by cases hx:u.corridor<;>simp_all
    rw [if_neg (by simp [emp])] at zm
    exact corridor_after_real st _ _ n (P+u.station.side.length+3) _ cap.2 (Nat.min_le_left _ _) (Nat.min_le_left _ _) (unit_ord ureal) sb z zm

#print axioms unit_real
end AFParamOrdinaryReal

