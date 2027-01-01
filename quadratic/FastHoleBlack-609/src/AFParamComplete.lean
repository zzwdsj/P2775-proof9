import AFParamPeakStage
import AFParamPeakHigh
import AFParamPeakEntry
namespace AFParamComplete
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
variable {T:RootedTree}
open AFParamInputCap
theorem max_fold (xs:List Nat) (init bound:Nat) (h:init≤bound) (hm:∀ v∈xs,v≤bound):
    xs.foldl max init≤bound:=by
  induction xs generalizing init with
  | nil=>simpa using h
  | cons v vs ih=>
    simp only [List.foldl_cons]
    exact ih _ (by have q:=hm v (by simp);omega) (fun x xm=>hm x (by simp [xm]))

def stageMax (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):Nat:=
  ((AFParamPeakOrdinary.events G s A C L).map (AFParamPeakStage.workspace (T:=T) C L)).foldl max 0

def tickets (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):=
  let xs:=layoutSchedule T.vertices.length L
  actualPropagateTickets C xs (activeTicket C xs (AFParameterExecution.parameterEvents G s A C L))

def ticketMax (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):Nat:=
  ((tickets G s A C L).map (AFParamPeakHigh.ticketWorkspace L)).foldl max 0

def leadWorkspace (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):Nat:=
  4*(AFParameterStart.entries G s A C).length+
  8*(releaseCurves (AFParameterStart.entries G s A C) L.leading.length (L.leading.countP Layer.realHole)
      (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) (trueLeadFee L)).length+
  4*(AFParameterStart.init G s A C L).length+20*T.vertices.length

def scheduleWords (C:Nat) (xs:List SchedUnit):Nat:=
  xs.length*(scaleList C).length+3*((scaleList C).map fun K=>scheduledAt C K xs).sum+(C+1)

def coreSpace (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):Nat:=
  AFParameterConstructor.setup G s C+
  AFParamPeakEntry.entryWorkspace G s A C+
  4*(AFParamFinal.finalPair G s A C L).2.length+
  4*(AFParamFinal.finalLabels G s A C L).length+
  45*(C+1)*(C+1)+scheduleWords C (layoutSchedule T.vertices.length L)+
  100*(T.vertices.length+3)+20*(C+3)

-- A conservative simultaneous-live bill: sum mutually exclusive phase
-- maxima, and *all* pending-inbox writes and selector calls (not just one).
-- Counts payload and bounded logical per-list metadata, not malloc capacity.
def peak (G:Scan.Adj T) (W:World) (L:AFSourceLayout.Layout):Nat:=
  let s:=W.robot
  let A:=W.holes
  let C:=capLiteral G W
  if s=T.root then AFParameterConstructor.setup G s C+100*(T.vertices.length+3) else
  coreSpace G s A C L+2*stageMax G s A C L+ticketMax G s A C L+leadWorkspace G s A C L+
  2*selectorCells (AFParamPeakOrdinary.leadCalls G s A C L++AFParamPeakOrdinary.calls G s A C L)+
  2*selectorCells (AFParamPeakHigh.highCalls G s A C L)

theorem stage_max_bound {s:Nat} {A:Holes} (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root)
    (va:ValidHoles T.cutTree A) (ha:A s=true) (nmax:T.vertices.length≤1000)
    (C:Nat) (hc:C≤T.vertices.length) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    stageMax G s A C L≤5600*((C+1)*(C+1)):=by
  apply max_fold _ _ _ (by omega)
  intro v vm
  obtain ⟨e,em,rfl⟩:=List.mem_map.mp vm
  exact AFParamPeakStage.workspace_bound G vs ns va ha nmax C hc L eq e em

theorem ticket_max_bound {s:Nat} {A:Holes} (G:Scan.Adj T) (vs:T.valid s)
    (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (C:Nat) (hc:C≤T.vertices.length) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    ticketMax G s A C L≤120*((T.vertices.length+3)*(C+3)):=by
  apply max_fold _ _ _ (by omega)
  intro v vm
  obtain ⟨t,tm,rfl⟩:=List.mem_map.mp vm
  have k:=(actual_propagate_iff C (layoutSchedule T.vertices.length L) _ t).mp tm
  exact AFParamPeakHigh.ticket_workspace vs va nmax C hc L eq t k.1 k.2.1

theorem lead_bound (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (hc:C≤T.vertices.length)
    (L:AFSourceLayout.Layout):
    leadWorkspace G s A C L≤300*((T.vertices.length+3)*(C+3)):=by
  have a:=AFParameterStart.entries_size G s A C
  have b:=(AFParameterStart.init_bounds G s A C L).2.1
  have c:=release_curve_count (AFParameterStart.entries G s A C) L.leading.length
    (L.leading.countP Layer.realHole) (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) (trueLeadFee L)
  have d:(C+1)*(C+1)≤(T.vertices.length+3)*(C+3):=Nat.mul_le_mul (by omega) (by omega)
  have e:T.vertices.length≤(T.vertices.length+3)*(C+3):=by
    have p:=Nat.mul_le_mul (show T.vertices.length≤T.vertices.length+3 by omega) (show 1≤C+3 by omega)
    simpa using p
  unfold leadWorkspace
  rw [Nat.mul_assoc] at a b
  omega

theorem schedule_words_bound (N C:Nat) (xs:List SchedUnit) (hc:C≤N)
    (mass:(xs.map SchedUnit.w).sum≤N) (th:(xs.map SchedUnit.T).sum≤88*N) (len:xs.length≤N):
    scheduleWords C xs≤2272*((N+3)*(C+3)):=by
  have b:=Nat.mul_le_mul len (scale_length C)
  have e:=AFParamSchedule.scheduled_parameter_total N C xs hc mass th
  have p:N*C≤(N+3)*(C+3):=Nat.mul_le_mul (by omega) (by omega)
  have n:N≤(N+3)*(C+3):=by
    have q:=Nat.mul_le_mul (show N≤N+3 by omega) (show 1≤C+3 by omega)
    simpa using q
  have q:C+3≤(N+3)*(C+3):=by simpa using Nat.mul_le_mul_right (C+3) (show 1≤N+3 by omega)
  rw [show N*(2*C)=2*(N*C) by ac_rfl] at b
  unfold scheduleWords
  omega

theorem core_bound {s:Nat} {A:Holes} (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root)
    (va:ValidHoles T.cutTree A) (ha:A s=true) (nmax:T.vertices.length≤1000)
    (C:Nat) (hc:C≤T.vertices.length) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    coreSpace G s A C L≤130000*((T.vertices.length+3)*(C+3)):=by
  let N:=T.vertices.length
  have a:=AFParameterConstructor.setup_bound G vs C hc
  have e:=AFParamPeakEntry.entry_workspace (A:=A) G vs ns C hc
  have w:=AFParamPeakWrites.total_writes G vs ns va ha nmax L eq C hc
  have f:=AFParamPeakStage.final_size G vs ns va ha nmax C hc L eq
  have geo:=layout_schedule_real_bounds vs va L eq
  have sch:=schedule_words_bound N C _ hc geo.2.1 geo.2.2.1 geo.2.2.2.1
  change scheduleWords C (layoutSchedule N L)≤2272*((N+3)*(C+3)) at sch
  have u:(C+1)*(C+1)≤(N+3)*(C+3):=Nat.mul_le_mul (by omega) (by omega)
  have p:N*C≤(N+3)*(C+3):=Nat.mul_le_mul (by omega) (by omega)
  have n:N+3≤(N+3)*(C+3):=by simpa using Nat.mul_le_mul_left (N+3) (show 1≤C+3 by omega)
  have q:C+3≤(N+3)*(C+3):=by simpa using Nat.mul_le_mul_right (C+3) (show 1≤N+3 by omega)
  change AFParameterConstructor.setup G s C≤257*((N+3)*(C+3)) at a
  change AFParamPeakEntry.entryWorkspace G s A C≤10000*((N+3)*(C+3)) at e
  change (AFParamFinal.finalPair G s A C L).2.length≤14528*N*C at w
  change (AFParamFinal.finalLabels G s A C L).length≤60*(C+1)*(C+1)+14528*N*C at f
  rw [Nat.mul_assoc] at w
  simp only [Nat.mul_assoc] at f
  unfold coreSpace
  change AFParameterConstructor.setup G s C+AFParamPeakEntry.entryWorkspace G s A C+
    4*(AFParamFinal.finalPair G s A C L).2.length+4*(AFParamFinal.finalLabels G s A C L).length+
    45*(C+1)*(C+1)+scheduleWords C (layoutSchedule N L)+100*(N+3)+20*(C+3)≤130000*((N+3)*(C+3))
  rw [Nat.mul_assoc 45]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem peak_bound {W:World} (G:Scan.Adj T) (vs:T.valid W.robot)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout)
    (eq:W.robot≠T.root→L.rows=rows T W.robot W.holes):
    peak G W L≤31000000*((T.vertices.length+3)*(capLiteral G W+3)):=by
  let C:=capLiteral G W
  have hc:C≤T.vertices.length:=cap_nonneg_le G W
  have u:(C+1)*(C+1)≤(T.vertices.length+3)*(C+3):=Nat.mul_le_mul (by omega) (by omega)
  have v:(T.vertices.length+1)*(C+1)≤(T.vertices.length+3)*(C+3):=Nat.mul_le_mul (by omega) (by omega)
  by_cases z:W.robot=T.root
  · have a:=AFParameterConstructor.setup_bound G vs C hc
    have b:T.vertices.length+3≤(T.vertices.length+3)*(C+3):=by simpa using Nat.mul_le_mul_left (T.vertices.length+3) (show 1≤C+3 by omega)
    unfold peak
    rw [if_pos z]
    change AFParameterConstructor.setup G W.robot C+100*(T.vertices.length+3)≤31000000*((T.vertices.length+3)*(C+3))
    omega
  · have a:=core_bound G vs z va ha nmax C hc L (eq z)
    have b:=stage_max_bound G vs z va ha nmax C hc L (eq z)
    have d:=ticket_max_bound G vs va nmax C hc L (eq z)
    have e:=lead_bound G W.robot W.holes C hc L
    have f:=AFParamPeakOrdinary.scratch G vs z va ha nmax C hc L (eq z)
    have h:=AFParamPeakHigh.scratch G vs z va ha nmax C hc L (eq z)
    unfold peak
    rw [if_neg z]
    change coreSpace G W.robot W.holes C L+2*stageMax G W.robot W.holes C L+ticketMax G W.robot W.holes C L+
      leadWorkspace G W.robot W.holes C L+
      2*selectorCells (AFParamPeakOrdinary.leadCalls G W.robot W.holes C L++AFParamPeakOrdinary.calls G W.robot W.holes C L)+
      2*selectorCells (AFParamPeakHigh.highCalls G W.robot W.holes C L)≤31000000*((T.vertices.length+3)*(C+3))
    omega

theorem result_time_space {W:World} (G:Scan.Adj T) (vs:T.valid W.robot)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout)
    (eq:W.robot≠T.root→L.rows=rows T W.robot W.holes):
    let U:=(T.vertices.length+3)*(min (roadBlack T W.robot W.holes) (trueHoles T W.robot W.holes)+1)
    resultSpec T W (AFParamTotal.answer G W L) ∧ AFParamTotal.wholeCharge G W L≤350001799*U ∧ peak G W L≤217000000*U:=by
  let m:=min (roadBlack T W.robot W.holes) (trueHoles T W.robot W.holes)
  have a:=AFParamTotal.exact_parameter_result_time G vs va ha nmax L eq
  have p:=peak_bound G vs va ha nmax L eq
  have cap:=cap_bound G W
  have c:capLiteral G W+3≤7*(m+1):=by dsimp [m];omega
  have u:=Nat.mul_le_mul_left (T.vertices.length+3) c
  have b:=Nat.mul_le_mul_left 31000000 u
  have e:31000000*((T.vertices.length+3)*(7*(m+1)))=217000000*((T.vertices.length+3)*(m+1)):=by
    calc _=(31000000*7)*((T.vertices.length+3)*(m+1)):=by ac_rfl
         _=_:=rfl
  rw [e] at b
  exact ⟨a.1,a.2,Nat.le_trans p b⟩
#print axioms stage_max_bound
#print axioms ticket_max_bound
#print axioms lead_bound
#print axioms schedule_words_bound
#print axioms core_bound
#print axioms peak_bound
#print axioms result_time_space
end AFParamComplete

