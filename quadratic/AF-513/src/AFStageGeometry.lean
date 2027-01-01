import AFStageTicket
namespace AFStageGeometry
open P2775Temporal.AFBridge
open AFZeroSmall (LayerUnit layerRows layerWeight thresholdAt)
theorem backwards_window_exact (xs:List Nat) (i:Nat) (hi:i<xs.length):
    ((windows 9 xs.reverse).reverse)[i]?=some (((xs.take (i+1)).drop (i-8)).sum):=by
  have le:i<(windows 9 xs.reverse).length:=by simp [window_length];omega
  rw [List.getElem?_reverse le,window_length,List.length_reverse]
  rw [window_at 9 xs.reverse (xs.length-1-i) (by simp;omega)]
  rw [List.drop_reverse,List.take_reverse,nat_sum_reverse]
  have h:xs.length-(xs.length-1-i)=i+1:=by omega
  rw [h]
  have h2:(xs.take (i+1)).length-9=i-8:=by simp [List.length_take,Nat.min_eq_left (by omega : i+1≤xs.length)]
  rw [h2]

theorem threshold_exact (n:Nat) (xs:List Nat) (i:Nat) (hi:i<xs.length):
    (thresholds n xs)[i]?=some (if i<8 then n else 8*(1+(((xs.take (i+1)).drop (i-8)).sum))):=by
  unfold thresholds
  rw [List.getElem?_map,List.getElem?_zipIdx,backwards_window_exact xs i hi]
  simp

theorem actual_threshold_exact (n:Nat) (L:AFSourceLayout.Layout) (i:Nat) (u:SchedUnit)
    (hi:i<L.units.length) (read:(layoutSchedule n L)[i]?=some u):
    (u.T:Int)=thresholdAt n L.units i:=by
  obtain ⟨v,vr,_,_,vt⟩:=layout_schedule_fields n L i hi
  rw [read] at vr
  have eq:u=v:=Option.some.inj vr
  rw [←eq] at vt
  have t:=threshold_exact n (layoutWeights L) i (by simpa [layoutWeights] using hi)
  rw [vt] at t
  have tu:=Option.some.inj t
  unfold thresholdAt
  rw [tu]
  by_cases h:i<8
  · simp [h]
  · simp [h,layoutWeights,←List.map_take,←List.map_drop,layerWeight]

theorem ticket_high_range (n:Nat) (L:AFSourceLayout.Layout) (t:Ticket)
    (tm:t∈allTickets n (layoutSchedule n L)) (non:t.2.2.1+1<t.2.2.2):
    8≤t.2.2.1 ∧ ∀ j,t.2.2.1≤j→j<t.2.2.2→thresholdAt n L.units j<(t.2.1:Int):=by
  let xs:=layoutSchedule n L
  have maps:=layout_schedule_maps n L
  have actual:xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w):=by rw [maps.1];exact maps.2.1
  obtain ⟨K,km,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨b,bm,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨k,kk,rfl⟩:=List.mem_map.mp tm
  have kp:1≤K ∧ K≤n:=(scale_props n).1 K km
  have kb:K≤k := (inventory_in_span n K k kp.1 kp.2).mp kk |>.1
  have B:K≤budget n K := (budget_spec n K kp.2 kp.1).2.1
  have bl:=partition_bounds (schedule_partition B xs).1 b bm
  change b.first+1<b.last at non
  have all:∀ j,b.first≤j→j<b.last→8≤j ∧ thresholdAt n L.units j<(k:Int):=by
    intro j lo hi
    have jcap:j<xs.length:=by omega
    let u:=xs[j]'jcap
    have rd:xs[j]?=some u:=List.getElem?_eq_getElem jcap
    have rr:=nonsingleton_regular K (budget n K) xs b bm non j u lo hi rd
    have light:=nonsingleton_light n K (budget n K) k xs actual kp.2 kb b bm non j u lo hi rd
    have jcap':j<L.units.length:=by simpa [xs,layout_schedule_length] using jcap
    have exactT:=actual_threshold_exact n L j u jcap' rd
    exact ⟨light.1,by rw [←exactT];omega⟩
  exact ⟨(all b.first (by omega) (by omega)).1,fun j lo hi=>(all j lo hi).2⟩
#print axioms backwards_window_exact
#print axioms threshold_exact
#print axioms actual_threshold_exact
#print axioms ticket_high_range
end AFStageGeometry
