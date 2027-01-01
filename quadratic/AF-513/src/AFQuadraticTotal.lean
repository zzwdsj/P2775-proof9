import AFStrictQuadratic
namespace AFStrictQuadratic
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

def modeledAnswer {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes)
    (L:AFSourceLayout.Layout):Int:=
    if s=T.root then 0 else finishResult (T.dep s) L.terminal (exactSourceFinal G s A L)

def modeledCharge {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes)
    (L:AFSourceLayout.Layout):Nat:=
    if s=T.root then 1 else
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
    let events:=exactSourceEvents G s A L
    let cs:=geometryCalls n xs events geometry
    let input:=(events.map fun e=>e.kept.length).sum
    let rows:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)

-- Unified theorem: fixed valid source rows, exact modeled C++ result and
-- the proved counted-event bound. It is NOT a theorem about raw C++
-- bytecode execution, compiler semantics or arbitrary machine memory.
theorem unified_result_charge {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout)
    (eq:s≠T.root→L.rows=rows T s A):
    resultSpec T ⟨s,A⟩ (modeledAnswer G s A L)∧
      modeledCharge G s A L≤50000000*(T.vertices.length+3)*(T.vertices.length+3):=by
  by_cases same:s=T.root
  · subst s
    simp only [modeledAnswer,modeledCharge,if_pos rfl,if_true]
    have bound:0<50000000*(T.vertices.length+3)*(T.vertices.length+3):=Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
    exact ⟨root_case_spec vs rfl va ha,by omega⟩
  · simp only [modeledAnswer,modeledCharge,same,if_false]
    exact ⟨quadratic_result G vs same va ha nmax L (eq same),full_charge_exact_causal G vs same va ha nmax L (eq same)⟩

-- For a nontrivial query actual_layout constructs the source leading
-- corridor, units, terminal by groupUnits from the real tree's rows, so
-- the model does not presume an externally supplied correct partition.
theorem actual_nontrivial_result_charge {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000):
    ∃ L:AFSourceLayout.Layout,L.rows=rows T s A∧
      resultSpec T ⟨s,A⟩ (modeledAnswer G s A L)∧
      modeledCharge G s A L≤50000000*(T.vertices.length+3)*(T.vertices.length+3):=by
  obtain ⟨L,eq⟩:=AFSourceLayout.actual_layout vs ns va
  exact ⟨L,eq,unified_result_charge G vs va ha nmax L (fun _=>eq)⟩

theorem actual_root_result_charge {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (same:s=T.root) (va:ValidHoles T.cutTree A) (ha:A s=true):
    resultSpec T ⟨s,A⟩ 0∧(1:Nat)≤50000000*(T.vertices.length+3)*(T.vertices.length+3):=
  ⟨root_case_spec vs same va ha,by have bound:0<50000000*(T.vertices.length+3)*(T.vertices.length+3):=Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega);omega⟩

#print axioms unified_result_charge
#print axioms actual_nontrivial_result_charge
#print axioms actual_root_result_charge
end AFStrictQuadratic
