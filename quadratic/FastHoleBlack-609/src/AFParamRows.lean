import AFParamSchedule
import AFFullCharge
namespace AFParamRows
open P2775Temporal.AFBridge AFParamSchedule

theorem build_past_parameter (N C : Nat) (xs : List SchedUnit)
    (m : (xs.map SchedUnit.w).sum≤N) (positive : ∀ u∈xs,1≤u.w) :
    ((scaleList C).map fun K=>((scheduleRun K (budget C K) xs).blocks.map buildPast).sum).sum≤24*N*C := by
  have atK : ∀ K∈scaleList C,
    ((scheduleRun K (budget C K) xs).blocks.map buildPast).sum≤4*N*budget C K := by
    intro K mem
    have kb:K≤budget C K := (budget_spec C K ((scale_props C).1 K mem).2 ((scale_props C).1 K mem).1).2.1
    have e:=map_sum_mono (scheduleRun K (budget C K) xs).blocks buildPast
      (fun b=>4*budget C K*b.weight) (build_past_bound K (budget C K) xs kb positive)
    rw [map_sum_mul,(schedule_partition kb xs).2.1] at e
    have q:=Nat.mul_le_mul_left (4*budget C K) m
    exact Nat.le_trans e (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)
  have e:=map_sum_mono (scaleList C) _ (fun K=>4*N*budget C K) atK
  rw [map_sum_mul] at e
  have q:=Nat.mul_le_mul_left (4*N) (budget_sum C)
  exact Nat.le_trans e (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)

theorem build_window_parameter (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : wins.sum≤6*N) (len : wins.length=xs.length) :
    ((scaleList C).map fun K=>((scheduleRun K (budget C K) xs).blocks.map (buildWindow wins)).sum).sum≤12*N*C := by
  have atK : ∀ K∈scaleList C,
    ((scheduleRun K (budget C K) xs).blocks.map (buildWindow wins)).sum≤6*N := by
    intro K mem
    have kb:K≤budget C K := (budget_spec C K ((scale_props C).1 K mem).2 ((scale_props C).1 K mem).1).2.1
    have part:=(schedule_partition kb xs).1
    have e:=map_sum_mono (scheduleRun K (budget C K) xs).blocks (buildWindow wins)
      (fun b=>intervalMass wins b.first b.last) (fun b _=>by
        change buildWindow wins b≤intervalMass wins b.first b.last
        unfold buildWindow; split <;> omega)
    rw [partition_interval part wins,←len] at e
    simp [pref] at e
    exact Nat.le_trans e m
  have e:=map_sum_mono (scaleList C) _ (fun _=>6*N) atK
  rw [sum_const] at e
  have q:=Nat.mul_le_mul_left (6*N) (scale_length C)
  exact Nat.le_trans e (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using q)

theorem shared_parameter (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : (xs.map SchedUnit.w).sum≤N) (positive : ∀ u∈xs,1≤u.w)
    (win : wins.sum≤6*N) (len : wins.length=xs.length) :
    sharedProxy C xs wins≤36*N*C := by
  have r:=build_past_parameter N C xs m positive
  have s:=build_window_parameter N C xs wins win len
  have eq : ∀ K, ((scheduleRun K (budget C K) xs).blocks.map
       (fun b=>buildPast b+buildWindow wins b)).sum=
       ((scheduleRun K (budget C K) xs).blocks.map buildPast).sum+
       ((scheduleRun K (budget C K) xs).blocks.map (buildWindow wins)).sum :=
       fun K=>map_sum_add _ _ _
  unfold sharedProxy
  simp only [eq,map_sum_add]
  rw [Nat.mul_assoc] at r s ⊢
  omega

theorem weighted_query_parameter (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (cap:C≤N) (m : (xs.map SchedUnit.w).sum≤N) (th : (xs.map SchedUnit.T).sum≤88*N)
    (len : wins.length=xs.length) (ulen : xs.length≤N) (hs : wins.sum≤6*N) :
    ((scaleList C).map fun K=>2*K*((scheduleRun K (budget C K) xs).blocks.map (queryRows C wins)).sum).sum≤908*N*C := by
  have eq : ∀ K∈scaleList C,
      2*K*((scheduleRun K (budget C K) xs).blocks.map (queryRows C wins)).sum
      ≤ C*scheduledAt C K xs+76*N*K := by
    intro K mem
    rw [scale_query_sum C K xs wins ((scale_props C).1 K mem).1 ((scale_props C).1 K mem).2 len]
    have mono := Nat.mul_le_mul_left (2*K) (show C*(scheduleRun K (budget C K) xs).blocks.length+32*xs.length+wins.sum ≤
      C*(scheduleRun K (budget C K) xs).blocks.length+38*N by omega)
    unfold scheduledAt
    simp only [Nat.mul_add] at mono ⊢
    have e : 2*K*(C*(scheduleRun K (budget C K) xs).blocks.length)=C*(2*K*(scheduleRun K (budget C K) xs).blocks.length) := by ac_rfl
    rw [e] at mono ⊢
    have z : 2*K*(38*N)=76*N*K := by
      rw [show 76=2*38 by decide]; ac_rfl
    rw [z] at mono
    exact mono
  have e:=map_sum_mono (scaleList C) _ _ eq
  rw [map_sum_add,map_sum_mul,map_sum_mul,List.map_id'] at e
  have seg:=scheduled_parameter_total N C xs cap m th
  have a:=Nat.mul_le_mul_left C seg
  have b:=Nat.mul_le_mul_left (76*N) (scale_sum C)
  have a' : C*((scaleList C).map (fun K=>scheduledAt C K xs)).sum≤756*(N*C) := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using a
  have b' : 76*N*(scaleList C).sum≤152*(N*C) := by
    calc
      _≤76*N*(2*C):=b
      _=(76*2)*(N*C):=by ac_rfl
      _=_:=rfl
  rw [Nat.mul_assoc]
  omega

theorem ticket_rows_parameter (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (cap:C≤N) (m : (xs.map SchedUnit.w).sum≤N) (th : (xs.map SchedUnit.T).sum≤88*N)
    (len : wins.length=xs.length) (ulen : xs.length≤N) (hs : wins.sum≤6*N) :
    ((allTickets C xs).map (ticketRows C wins)).sum≤908*N*C := by
  unfold allTickets
  rw [flatmap_weight]
  simp only [scale_ticket_rows]
  have e:=map_sum_mono (scaleList C) _
    (fun K=>2*K*((scheduleRun K (budget C K) xs).blocks.map (queryRows C wins)).sum)
    (fun K mem=>by apply Nat.mul_le_mul_right; exact span_width_bound C K ((scale_props C).1 K mem).1)
  exact Nat.le_trans e (weighted_query_parameter N C xs wins cap m th len ulen hs)

theorem ordinary_rows_parameter (N C : Nat) (ss : List OrdinaryGroups)
    (ok : ∀ s∈ss,s.ok C)
    (p : (ss.map OrdinaryGroups.P).sum≤883*N)
    (w : (ss.map (fun s=>s.J+s.r)).sum≤N) (len : ss.length≤N) :
    (ss.map OrdinaryGroups.rowBill).sum≤31941*N*(C+1) := by
  have q:=map_sum_mono ss OrdinaryGroups.rowBill (fun s=>9*(C+1)*s.width)
    (fun s m=>ordinary_site_rows C s (ok s m))
  rw [map_sum_mul] at q
  have bill : (ss.map OrdinaryGroups.width).sum≤3549*N := by
    unfold OrdinaryGroups.width
    rw [map_sum_add,map_sum_add,map_sum_mul,map_sum_mul,sum_const]
    omega
  have h:=Nat.mul_le_mul_left (9*(C+1)) bill
  exact Nat.le_trans q (by
    calc
      _≤9*(C+1)*(3549*N):=h
      _=(9*3549)*(N*(C+1)):=by ac_rfl
      _=_:=by simp [Nat.mul_assoc])

theorem setup_parameter (N C : Nat) (xs : List SchedUnit)
    (cap:C≤N) (m : (xs.map SchedUnit.w).sum≤N)
    (th : (xs.map SchedUnit.T).sum≤88*N) (len : xs.length≤N) :
    5*xs.length*(scaleList C).length+
      ((scaleList C).map (budget C)).sum+
      ((scaleList C).map fun K=>scheduledAt C K xs).sum+80*N
        ≤852*N*(C+1) := by
  have a:=Nat.mul_le_mul (Nat.mul_le_mul_left 5 len) (scale_length C)
  have b:=budget_sum C
  have c:=scheduled_parameter_total N C xs cap m th
  have f : 5*N*(2*C)=10*(N*C) := by rw [show 10=5*2 by decide]; ac_rfl
  rw [f] at a
  simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at a ⊢
  omega

#print axioms build_past_parameter
#print axioms build_window_parameter
#print axioms shared_parameter
#print axioms weighted_query_parameter
#print axioms ticket_rows_parameter
#print axioms ordinary_rows_parameter
#print axioms setup_parameter
end AFParamRows

