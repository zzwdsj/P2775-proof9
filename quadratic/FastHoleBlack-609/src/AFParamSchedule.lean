import AFSelectorCharge
import AFScheduleBands
namespace AFParamSchedule
open P2775Temporal.AFBridge

theorem natural_parameter (N C : Nat) (xs : List SchedUnit)
    (mass : (xs.map SchedUnit.w).sum≤N) (th : (xs.map SchedUnit.T).sum≤88*N) :
    naturalBill (scaleList C) xs≤182*N := by
  rw [natural_bill_transpose]
  have q:=map_sum_mono xs (fun u=>
      ((scaleList C).filter (fun K=>decide (K≤u.T+3*u.w))).sum)
      (fun u=>2*(u.T+3*u.w)) (fun u _=>by
       apply geo_sum
       · intro K m
         have v:=(List.mem_filter.mp m).2
         simpa using v
       · exact List.Pairwise.filter _ (scale_props C).2)
  rw [map_sum_mul,map_sum_add,map_sum_mul] at q
  omega

def artAt (C K : Nat) (xs : List SchedUnit) :=
  K*(scheduleRun K (budget C K) xs).artificial

-- Charge C*K times artificial count, then sum over scales BEFORE
-- cancelling C. Using physical N inside budget sqrt would lose the target.
theorem art_scale (N C K : Nat) (xs : List SchedUnit)
    (mass : (xs.map SchedUnit.w).sum≤N) (kp : 1≤K) (kn : K≤C) :
    C*artAt C K xs≤2*N*budget C K := by
  let B:=budget C K
  let art:=(scheduleRun K B xs).artificial
  have h:=schedule_run_bounds K B xs
  have b:=budget_spec C K kn kp
  have wa : B*art≤2*N := by change B*(scheduleRun K B xs).artificial≤2*N; omega
  have e:=Nat.mul_le_mul_right art b.2.2.2.1
  have f:=Nat.mul_le_mul_left B wa
  unfold artAt
  change C*(K*art)≤2*N*B
  calc
    _=C*K*art:=by ac_rfl
    _≤B*B*art:=e
    _=B*(B*art):=by ac_rfl
    _≤B*(2*N):=f
    _=2*N*B:=by ac_rfl

theorem art_total (N C : Nat) (xs : List SchedUnit)
    (mass : (xs.map SchedUnit.w).sum≤N) :
    ((scaleList C).map fun K=>artAt C K xs).sum≤12*N := by
  by_cases hz:C=0
  · subst C; simp [scaleList,scaleLoop]
  · have q:=map_sum_mono (scaleList C) (fun K=>C*artAt C K xs)
      (fun K=>2*N*budget C K) (fun K mk=>art_scale N C K xs mass
        ((scale_props C).1 K mk).1 ((scale_props C).1 K mk).2)
    rw [map_sum_mul,map_sum_mul] at q
    have e:=Nat.mul_le_mul_left (2*N) (budget_sum C)
    have f : C*((scaleList C).map fun K=>artAt C K xs).sum≤C*(12*N) := by
      calc
        _≤2*N*((scaleList C).map (budget C)).sum:=q
        _≤2*N*(6*C):=e
        _=C*(12*N):=by rw [show 12=2*6 by decide]; ac_rfl
    exact Nat.le_of_mul_le_mul_left f (by omega)

theorem scheduled_scale_parameter (C K : Nat) (xs : List SchedUnit) :
    scheduledAt C K xs≤4*(K*naturalCount K xs)+2*artAt C K xs+2*K := by
  have h:=schedule_run_bounds K (budget C K) xs
  have q:=Nat.mul_le_mul_left (2*K) h.1
  unfold scheduledAt artAt naturalCount
  simp only [Nat.mul_add,Nat.mul_one] at q
  change 2*K*(scheduleRun K (budget C K) xs).blocks.length≤
    2*K*(2*xs.countP (fun u=>decide (u.T+3*u.w≥K)))+
      2*K*(scheduleRun K (budget C K) xs).artificial+2*K at q
  have a : 2*K*(2*xs.countP (fun u=>decide (u.T+3*u.w≥K))) =
      4*(K*xs.countP (fun u=>decide (u.T+3*u.w≥K))) := by
    rw [show 4=2*2 by decide]; ac_rfl
  rw [a] at q
  simpa [Nat.mul_assoc] using q

theorem scheduled_parameter_total (N C : Nat) (xs : List SchedUnit)
    (cap : C≤N) (mass : (xs.map SchedUnit.w).sum≤N)
    (th : (xs.map SchedUnit.T).sum≤88*N) :
    ((scaleList C).map fun K=>scheduledAt C K xs).sum≤756*N := by
  have q:=map_sum_mono (scaleList C) (fun K=>scheduledAt C K xs)
    (fun K=>4*(K*naturalCount K xs)+2*artAt C K xs+2*K)
    (fun K _=>scheduled_scale_parameter C K xs)
  rw [map_sum_add,map_sum_add,map_sum_mul,map_sum_mul,map_sum_mul,List.map_id'] at q
  have a:=natural_parameter N C xs mass th
  have b:=art_total N C xs mass
  have c:=scale_sum C
  unfold naturalBill at a
  omega

theorem tickets_parameter (N C : Nat) (xs : List SchedUnit)
    (cap:C≤N) (mass : (xs.map SchedUnit.w).sum≤N)
    (th : (xs.map SchedUnit.T).sum≤88*N) :
    (allTickets C xs).length≤756*N := by
  unfold allTickets
  rw [List.length_flatMap]
  simp only [scale_ticket_length]
  have e:=map_sum_mono (scaleList C) (fun K=>actualSegments C K xs)
    (fun K=>scheduledAt C K xs) (fun K mem=>by
      apply Nat.mul_le_mul_right
      exact span_width_bound C K ((scale_props C).1 K mem).1)
  exact Nat.le_trans e (scheduled_parameter_total N C xs cap mass th)

theorem start_parameter (N C : Nat) (xs : List SchedUnit)
    (cap:C≤N) (mass : (xs.map SchedUnit.w).sum≤N)
    (th : (xs.map SchedUnit.T).sum≤88*N) :
    ((List.range xs.length).map (siteCredit (startRecords C xs))).sum≤756*N := by
  rw [site_credit_sum _ _ (records_range C xs),records_sum]
  exact scheduled_parameter_total N C xs cap mass th

theorem width_parameter (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (cap:C≤N) (m : (xs.map SchedUnit.w).sum≤N) (th : (xs.map SchedUnit.T).sum≤88*N)
    (len : wins.length=xs.length) (ulen : xs.length≤N) (w : wins.sum≤6*N) :
    (siteWidths C xs wins).sum≤883*N ∧ (siteWidths C xs wins).length=xs.length := by
  have h:=start_parameter N C xs cap m th
  have c : (xs.map fun u=>33+u.T).sum=33*xs.length+(xs.map SchedUnit.T).sum := by
    rw [map_sum_add, sum_const]
  unfold siteWidths
  constructor
  · rw [zip_add_sum _ _ (by simp [List.length_zipWith,len]),
      zip_add_sum _ _ (by simp [len]),c]
    omega
  · simp [List.length_zipWith,len]

theorem ordinary_input_parameter (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (cap:C≤N) (m : (xs.map SchedUnit.w).sum≤N) (th : (xs.map SchedUnit.T).sum≤88*N)
    (len : wins.length=xs.length) (ulen : xs.length≤N) (w : wins.sum≤6*N)
    (fs : List (List Label)) (h : BandSchedule C (siteWidths C xs wins) fs) :
    (fs.map List.length).sum≤15912*N*(C+1) := by
  have q:=ordinary_band_sum C _ fs h
  have e:=width_parameter N C xs wins cap m th len ulen w
  have t:=Nat.mul_le_mul_left (18*(C+1))
    (show (siteWidths C xs wins).sum+(siteWidths C xs wins).length≤884*N by omega)
  exact Nat.le_trans q (Nat.le_trans t
    (by rw [show 18*(C+1)*(884*N)=15912*N*(C+1) by
      calc
        _=(18*884)*(N*(C+1)) := by ac_rfl
        _=_:=by simp [Nat.mul_assoc]]; exact Nat.le_refl _))

#print axioms natural_parameter
#print axioms art_scale
#print axioms art_total
#print axioms scheduled_parameter_total
#print axioms tickets_parameter
#print axioms start_parameter
#print axioms width_parameter
#print axioms ordinary_input_parameter
end AFParamSchedule

