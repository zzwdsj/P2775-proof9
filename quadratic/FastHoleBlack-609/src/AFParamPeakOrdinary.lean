import AFParamTotal
import AFSelectorSpace
namespace AFParamPeakOrdinary
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
variable {T:RootedTree}
def events (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):=AFParameterExecution.parameterEvents G s A C L

def site (C:Nat) (L:AFSourceLayout.Layout) (e:StageEvent):=AFParameterGeometry.site T.vertices.length C L e.index

theorem groups_eq (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout)
    (e:StageEvent) (em:e∈events G s A C L):
    e.groups=exactSiteGroups (site (T:=T) C L e) e.kept:=by
  let N:=T.vertices.length
  have hi:=AFParamEvents.event_index G s A C L e em
  obtain ⟨a,mem,g⟩:=exact_event_site C (layoutSchedule N L) (layoutWins L) (AFParameterGeometry.geometry C L)
    0 (AFParameterGeometry.sites N C L) (AFParameterStart.init G s A C L) [] e em
  change (AFParameterGeometry.sites N C L)[e.index-0]?=some a at mem
  simp [AFParameterGeometry.sites,List.getElem?_map,List.getElem?_range hi] at mem
  rw [g,←mem]
  rfl

def calls (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):=
  (events G s A C L).flatMap fun e=>ordinarySiteCalls (site (T:=T) C L e) e.kept

def leadCalls (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):=
  if L.leading.length=0 then [] else
  ordinaryBatchCalls trueLeadTriangle .release (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) L.leading.length
    (releaseCurves (AFParameterStart.entries G s A C) L.leading.length (L.leading.countP Layer.realHole)
      (min C (sourceLeadHoles L)) (min C (sourceLeadTasks L)) (trueLeadFee L))

theorem calls_rows (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):
    ((calls G s A C L).map SelectCharge.rows).sum=
    ((events G s A C L).map fun e=>e.groups.rowBill).sum:=by
  unfold calls
  rw [sum_flat_map_nat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e em
  rw [ordinary_site_call_rows,←groups_eq G s A C L e em]

theorem calls_cols (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):
    ((calls G s A C L).map SelectCharge.cols).sum≤
    50*((events G s A C L).map fun e=>e.kept.length).sum+
    4*((events G s A C L).map fun e=>e.groups.rowBill).sum:=by
  unfold calls
  rw [sum_flat_map_nat]
  have q:=map_sum_mono (events G s A C L)
    (fun e=>((ordinarySiteCalls (site (T:=T) C L e) e.kept).map SelectCharge.cols).sum)
    (fun e=>50*e.kept.length+4*e.groups.rowBill)
    (fun e em=>by dsimp only;rw [groups_eq G s A C L e em];exact ordinary_site_call_cols _ _)
  rw [map_sum_add,map_sum_mul,map_sum_mul] at q
  exact q

theorem lead_counts (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout):
    ((leadCalls G s A C L).map SelectCharge.rows).sum=AFParameterStart.leadingRows G s A C L ∧
    ((leadCalls G s A C L).map SelectCharge.cols).sum≤(AFParameterStart.entries G s A C).length:=by
  unfold leadCalls AFParameterStart.leadingRows
  split
  · simp
  · rw [ordinary_batch_rows,ordinary_batch_cols]
    exact ⟨rfl,release_curve_count _ _ _ _ _ _⟩

set_option maxHeartbeats 1200000 in
theorem totals (G:Scan.Adj T) {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (C:Nat) (hc:C≤T.vertices.length)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    let U:=(T.vertices.length+1)*(C+1)
    ((events G s A C L).map fun e=>e.kept.length).sum≤16000*U ∧
    ((events G s A C L).map fun e=>e.groups.rowBill).sum+AFParameterStart.leadingRows G s A C L≤31977*U ∧
    (AFParameterStart.entries G s A C).length≤3*U:=by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let geom:=AFParameterGeometry.geometry C L
  let as:=AFParameterGeometry.sites N C L
  let fs:=AFParameterStart.init G s A C L
  let es:=events G s A C L
  let gs:=es.map StageEvent.groups
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  change (xs.map SchedUnit.w).sum≤N at mass
  change xs.length≤N at ulen
  have plan:SitePlan C xs wins len 0 as:=AFParameterGeometry.source_plan vs va L eq C
  have val:=AFParameterExecution.parameter_source_valid G vs ns va ha nmax C hc L eq
  have lead:=AFParameterStart.init_bounds G s A C L
  have init:=AFParameterStart.entries_size G s A C
  have kep:=AFParameterExecution.parameter_kept_bound N C hc xs wins len geom as plan fs [] val.1 mass th ulen win
    (fun e em hp=>(val.2.2 e em).2.2.2.2 hp)
  have ef:(es.map StageEvent.index=List.range' 0 as.length ∧ es.map (fun e=>e.groups.P)=as.map SiteArgs.P ∧ es.map (fun e=>e.groups.J+e.groups.r)=as.map (fun a=>a.J+a.r)):=exact_event_fields C xs wins geom 0 as fs []
  have el:es.length=as.length:=exact_event_length C xs wins geom 0 as fs []
  have pf:=site_plan_fields C xs wins len 0 as plan
  have pl:as.length≤xs.length := by by_cases z:as=[];simp [z];have h:=pf.1 z;omega
  have w1:(as.map SiteArgs.P).sum≤(siteWidths C xs wins).sum:=by
    rw [pf.2.1];exact sublist_nat_sum ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have w2:=sublist_nat_sum (((List.take_sublist as.length (xs.drop 0)).trans (List.drop_sublist 0 xs)).map SchedUnit.w)
  have ww:=AFParamSchedule.width_parameter N C xs wins hc mass th len ulen win
  have gok:∀ g∈gs,g.ok C:=by intro g gm;obtain ⟨e,em,rfl⟩:=List.mem_map.mp gm;exact (val.2.2 e em).2.1
  have rCap:=AFParamRows.ordinary_rows_parameter N C gs gok
    (by unfold gs;rw [List.map_map];change (es.map (fun e=>e.groups.P)).sum≤_;rw [ef.2.1];omega)
    (by unfold gs;rw [List.map_map];change (es.map (fun e=>e.groups.J+e.groups.r)).sum≤_;rw [ef.2.2];have z:=pf.2.2;omega)
    (by unfold gs;rw [List.length_map,el];omega)
  unfold gs at rCap
  rw [List.map_map] at rCap
  have U1 : N*(C+1)≤(N+1)*(C+1) := Nat.mul_le_mul_right _ (by omega)
  have U2 : (C+1)*(C+1)≤(N+1)*(C+1) := Nat.mul_le_mul_right _ (by omega)
  have iCap:(es.map fun e=>e.kept.length).sum≤16000*((N+1)*(C+1)):=by
    change (es.map fun e=>e.kept.length).sum≤15912*N*(C+1)+fs.length at kep
    have f:fs.length≤60*(C+1)*(C+1):=lead.2.1
    rw [Nat.mul_assoc] at kep f
    omega
  have rowsCap:(es.map fun e=>e.groups.rowBill).sum+AFParameterStart.leadingRows G s A C L≤31977*((N+1)*(C+1)):=by
    change (es.map fun e=>e.groups.rowBill).sum≤31941*N*(C+1) at rCap
    have l:=lead.2.2
    rw [Nat.mul_assoc] at rCap l
    omega
  have inCap:(AFParameterStart.entries G s A C).length≤3*((N+1)*(C+1)):=by
    rw [Nat.mul_assoc] at init
    omega
  exact ⟨iCap,rowsCap,inCap⟩

theorem scratch {s:Nat} {A:Holes} (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root)
    (va:ValidHoles T.cutTree A) (ha:A s=true) (nmax:T.vertices.length≤1000)
    (C:Nat) (hc:C≤T.vertices.length) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    selectorCells (leadCalls G s A C L++calls G s A C L)≤12000000*((T.vertices.length+1)*(C+1)):=by
  have h:=totals G vs ns va ha nmax C hc L eq
  have r:=calls_rows G s A C L
  have c:=calls_cols G s A C L
  have a:=lead_counts G s A C L
  rw [selector_cells_sum,List.map_append,List.map_append,sum_nat_append17,sum_nat_append17]
  dsimp only at h
  omega
#print axioms groups_eq
#print axioms calls_rows
#print axioms calls_cols
#print axioms lead_counts
#print axioms totals
#print axioms scratch
end AFParamPeakOrdinary

