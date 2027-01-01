import AFMachineSite
namespace AFMachineLead
open AFMachineAudit AFMachineOrdinary AFMachineNumeric AFMachineSite
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

theorem source_lead_curves_machine {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A) :
    let fs:=wholeFastLabels G s A
    let r:=L.leading.length
    let H:=L.leading.countP Layer.realHole
    let holes:=sourceLeadHoles L
    let tasks:=sourceLeadTasks L
    BatchSafe trueLeadTriangle .release holes tasks r (releaseCurves fs r H holes tasks (trueLeadFee L)) := by
  let n:=T.vertices.length
  let fs:=wholeFastLabels G s A
  let r:=L.leading.length
  let H:=L.leading.countP Layer.realHole
  let holes:=sourceLeadHoles L
  let tasks:=sourceLeadTasks L
  have caps:=source_lead_bounds vs va L eq
  have len:r≤n:=leading_length_bound vs L eq
  have rc:r≤1000:=by omega
  have hc:holes≤1000:=by have:holes≤n:=caps.2.1;omega
  have tc:tasks≤1000:=by have:tasks≤n:=caps.2.2;omega
  have h:trimCap n fs:=first_e_cap G vs va
  have inp:inputCap n n fs:=⟨fun v m=>(h v m).1,fun v m=>(h v m).2,fun v m=>Or.inl (h v m).2.1⟩
  have raw:=whole_fast_cost G vs ns va ha
  have sq:=bounded_mul (show 0≤(n:Int) ∧ (n:Int)≤1000 by omega) (show 0≤(n:Int)∧(n:Int)≤1000 by omega)
  have prod:=bounded_mul (show 0≤(n:Int) ∧ (n:Int)≤1000 by omega) (show 0≤(r:Int)∧(r:Int)≤1000 by omega)
  have cost:∀ v∈fs,0≤trueLeadFee L v ∧ trueLeadFee L v≤60000000:=by
    intro v vm
    have c:=raw v vm
    rw [Int.natCast_mul] at c
    change 0≤v.c ∧ v.c≤40*((n:Int)*n) at c
    have valid:=h v vm
    have y:=actual_chain_fee_bound n v (L.leading.map Layer.realHole) valid.1 valid.2.1 valid.2.2 (by simpa using len)
    rw [List.length_map,Int.mul_assoc] at y
    unfold trueLeadFee
    change 0≤actualChainFee v (L.leading.map Layer.realHole) ∧ actualChainFee v (L.leading.map Layer.realHole)≤60000000
    change v.c≤actualChainFee v (L.leading.map Layer.realHole) ∧ actualChainFee v (L.leading.map Layer.realHole)≤v.c+3*((n:Int)*r) at y
    omega
  have tri:∀ t,0≤t→t≤(r:Int)→0≤trueLeadTriangle t ∧ trueLeadTriangle t≤2000000:=by
    intro t lo hi
    have a:=triangle t (by omega)
    change 0≤t*(t+1)/2 ∧ t*(t+1)/2≤2000000
    omega
  let cs:=releaseCurves fs r H holes tasks (trueLeadFee L)
  have safe:∀ c∈cs,CurveSafe c:=release_curve_safe n n r H holes tasks fs (trueLeadFee L) nmax inp caps.2.1 caps.2.2 caps.1 cost
  change BatchSafe trueLeadTriangle .release holes tasks r cs
  intro rr rm i j hi hj
  have d:=release_group_A_bound fs r H holes tasks (trueLeadFee L) rr rm
  exact probe_word trueLeadTriangle .release holes tasks r hc tc rc cs safe rr rm d tri i j hi hj

#print axioms source_lead_curves_machine
end AFMachineLead
