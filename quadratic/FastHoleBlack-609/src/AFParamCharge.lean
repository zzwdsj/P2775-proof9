import AFParamRows
namespace AFParamCharge
open P2775Temporal.AFBridge AFParamSchedule AFParamRows

theorem parking_parameter (N C : Nat) (xs : List SchedUnit)
    (cap:C≤N) (mass : (xs.map SchedUnit.w).sum≤N) (th : (xs.map SchedUnit.T).sum≤88*N) :
    allParkingProxy C xs≤7600*N*(C+1) := by
  have e : ∀ K∈scaleList C,
      spanWidth C K*((scheduleRun K (budget C K) xs).blocks.map (fun b=>10*(C+b.weight+1))).sum
      ≤10*(C+1)*scheduledAt C K xs+20*N*K := by
    intro K mem
    let bs:=(scheduleRun K (budget C K) xs).blocks
    have kb:K≤budget C K := (budget_spec C K ((scale_props C).1 K mem).2 ((scale_props C).1 K mem).1).2.1
    have sw:=span_width_bound C K ((scale_props C).1 K mem).1
    have sum_eq : (bs.map (fun b=>10*(C+b.weight+1))).sum =
        10*((C+1)*bs.length+(bs.map SchedBlock.weight).sum) := by
      rw [map_sum_mul]
      have q : bs.map (fun b=>C+b.weight+1)=bs.map (fun b=>C+1+b.weight) := by
        apply List.map_congr_left; intro b _; omega
      rw [q,map_sum_add,sum_const]
    change spanWidth C K*(bs.map (fun b=>10*(C+b.weight+1))).sum≤10*(C+1)*(2*K*bs.length)+20*N*K
    rw [sum_eq,(schedule_partition kb xs).2.1]
    have q:=Nat.mul_le_mul_left 10 (Nat.add_le_add_left mass ((C+1)*bs.length))
    have a:=Nat.mul_le_mul sw q
    have r : 2*K*(10*((C+1)*bs.length+N))=10*(C+1)*(2*K*bs.length)+20*N*K := by
      rw [Nat.mul_add,Nat.mul_add]
      have x : 2*K*(10*((C+1)*bs.length))=10*(C+1)*(2*K*bs.length) := by ac_rfl
      have y : 2*K*(10*N)=20*N*K := by rw [show 20=2*10 by decide];ac_rfl
      rw [x,y]
    exact Nat.le_trans a (by rw [r]; exact Nat.le_refl _)
  unfold allParkingProxy
  have h:=map_sum_mono (scaleList C) _ _ e
  rw [map_sum_add,map_sum_mul,map_sum_mul,List.map_id'] at h
  have a:=Nat.mul_le_mul_left (10*(C+1)) (scheduled_parameter_total N C xs cap mass th)
  have b:=Nat.mul_le_mul_left (20*N) (scale_sum C)
  have a' : 10*(C+1)*((scaleList C).map (fun K=>scheduledAt C K xs)).sum≤7560*(N*(C+1)) := by
    calc
      _≤10*(C+1)*(756*N):=a
      _=(10*756)*(N*(C+1)):=by ac_rfl
      _=_:=rfl
  have b' : 20*N*(scaleList C).sum≤40*(N*(C+1)) := by
    calc
      _≤20*N*(2*C):=b
      _=40*(N*C):=by rw [show 40=20*2 by decide]; ac_rfl
      _≤40*(N*(C+1)):=Nat.mul_le_mul_left 40 (Nat.mul_le_mul_left N (by omega))
  rw [Nat.mul_assoc]
  omega

theorem actual_ticket_parameter (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (cap:C≤N) (m : (xs.map SchedUnit.w).sum≤N) (th : (xs.map SchedUnit.T).sum≤88*N)
    (len : wins.length=xs.length) (ulen : xs.length≤N) (hs : wins.sum≤6*N)
    (cs : List TicketCall) (nd : (cs.map TicketCall.ticket).Nodup)
    (sub : ∀ c∈cs,c.ticket∈allTickets C xs) (ok : ∀ c∈cs,c.ok C wins) :
    let flat:=cs.flatMap TicketCall.calls
    (flat.map SelectCharge.rows).sum≤908*N*C ∧
      (flat.map SelectCharge.cols).sum≤265356*N*(C+1) ∧ ∀ c∈flat,c.ok := by
  have sub' : ∀ t∈cs.map TicketCall.ticket,t∈allTickets C xs := by
    intro t tm
    obtain ⟨c,cm,rfl⟩:=List.mem_map.mp tm
    exact sub c cm
  have count:=nodup_subset_le (cs.map TicketCall.ticket) (allTickets C xs) nd sub'
  rw [List.length_map] at count
  have totalCount:=tickets_parameter N C xs cap m th
  have w:=nodup_weight_subset (cs.map TicketCall.ticket) (allTickets C xs) (ticketRows C wins) nd sub'
  rw [List.map_map] at w
  have totalRows:=ticket_rows_parameter N C xs wins cap m th len ulen hs
  have row:=map_sum_mono cs TicketCall.rows (fun c=>ticketRows C wins c.ticket) (fun c m=>(ok c m).1)
  have col : ∀ c∈cs,c.cols≤39*(9*(C+1)) := by
    intro c cm
    have h:=ok c cm
    have q:=map_sum_mono c.calls SelectCharge.cols (fun _=>9*(C+1)) (fun a am=>(h.2.2 a am).1)
    rw [sum_const] at q
    have p:=Nat.mul_le_mul_left (9*(C+1)) h.2.1
    exact Nat.le_trans q (by simpa [Nat.mul_comm] using p)
  have cols:=map_sum_mono cs TicketCall.cols (fun _=>39*(9*(C+1))) col
  rw [sum_const] at cols
  have totalCol:=Nat.mul_le_mul_left (39*(9*(C+1))) (Nat.le_trans count totalCount)
  have ee : 39*(9*(C+1))*(756*N)=265356*N*(C+1) := by
    calc
      _=(39*9*756)*(N*(C+1)):=by ac_rfl
      _=_:=by simp [Nat.mul_assoc]
  rw [ee] at totalCol
  refine ⟨?_,?_,?_⟩
  · rw [flatmap_weight]
    change (cs.map TicketCall.rows).sum≤_
    exact Nat.le_trans row (Nat.le_trans w totalRows)
  · rw [flatmap_weight]
    exact Nat.le_trans cols totalCol
  · intro c m
    obtain ⟨s,sm,cm⟩:=List.mem_flatMap.mp m
    exact (ok s sm).2.2 c cm |>.2

def literalParameter (N C : Nat) (a : OrdinaryLoopLedger) :=
  let U := (N+1)*(C+1)
  a.input≤16000*U ∧ a.rows≤31977*U ∧ a.initInput≤3*U ∧
  a.chainInput≤40*a.input+4*a.rows+a.initInput ∧
  a.curveColumns≤10*a.input+a.chainInput ∧
  a.directOffers≤40*a.input+8*a.chainInput+4*a.rows ∧
  a.probes≤37*a.rows+25*a.curveColumns ∧
  a.radix≤10*a.curveColumns+128*U

theorem ordinary_bill_parameter (N C : Nat) (a : OrdinaryLoopLedger) (h : literalParameter N C a) :
    a.bill≤42000000*((N+1)*(C+1)) := by
  obtain ⟨i,r,e,c,col,o,p,rad⟩:=h
  unfold OrdinaryLoopLedger.bill
  omega

theorem selector_bill_parameter (N C : Nat) (ss : List SelectCharge)
    (h : ∀ s∈ss,s.ok)
    (rows : (ss.map SelectCharge.rows).sum≤908*N*C)
    (cols : (ss.map SelectCharge.cols).sum≤265356*N*(C+1)) :
    (ss.map SelectCharge.probes).sum≤6667496*(N*(C+1)) := by
  have e:=combined_select_charge ss h
  have r:=Nat.mul_le_mul_left 37 rows
  have c:=Nat.mul_le_mul_left 25 cols
  have r' : 37*(ss.map SelectCharge.rows).sum≤33596*(N*(C+1)) := by
    calc
      _≤37*(908*N*C):=r
      _=(37*908)*(N*C):=by ac_rfl
      _≤33596*(N*(C+1)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have c' : 25*(ss.map SelectCharge.cols).sum≤6633900*(N*(C+1)) := by
    calc
      _≤25*(265356*N*(C+1)):=c
      _=(25*265356)*(N*(C+1)):=by ac_rfl
      _=_:=rfl
  omega

def mainParameter (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (ordinary : OrdinaryLoopLedger) (seg : List SelectCharge) :=
  5*xs.length*(scaleList C).length+((scaleList C).map (budget C)).sum+
    ((scaleList C).map fun K=>scheduledAt C K xs).sum+80*N+
    sharedProxy C xs wins+allParkingProxy C xs+
    ordinary.bill+(seg.map SelectCharge.probes).sum+
    16*(seg.map SelectCharge.rows).sum+10*N*(C+1)

theorem main_parameter_bound (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (cap:C≤N) (mass : (xs.map SchedUnit.w).sum≤N) (th : (xs.map SchedUnit.T).sum≤88*N)
    (ulen : xs.length≤N) (positive : ∀ u∈xs,1≤u.w)
    (win : wins.sum≤6*N) (wl : wins.length=xs.length)
    (ordinary : OrdinaryLoopLedger) (ord : literalParameter N C ordinary)
    (seg : List SelectCharge) (sok : ∀ s∈seg,s.ok)
    (sr : (seg.map SelectCharge.rows).sum≤908*N*C)
    (sc : (seg.map SelectCharge.cols).sum≤265356*N*(C+1)) :
    mainParameter N C xs wins ordinary seg≤49000000*((N+1)*(C+1)) := by
  have a:=setup_parameter N C xs cap mass th ulen
  have b:=shared_parameter N C xs wins mass positive win wl
  have c:=parking_parameter N C xs cap mass th
  have d:=ordinary_bill_parameter N C ordinary ord
  have e:=selector_bill_parameter N C seg sok sr sc
  have n1:N*C≤(N+1)*(C+1) := Nat.mul_le_mul (by omega) (by omega)
  have n2:N*(C+1)≤(N+1)*(C+1) := Nat.mul_le_mul_right _ (by omega)
  unfold mainParameter
  simp only [Nat.mul_assoc] at a b c sr ⊢
  omega

#print axioms parking_parameter
#print axioms actual_ticket_parameter
#print axioms ordinary_bill_parameter
#print axioms selector_bill_parameter
#print axioms main_parameter_bound
end AFParamCharge

