import AFParameterFinalCharge
import AFHoleGeometry
namespace AFParameterConstructor
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T:RootedTree}

-- Every emitted signed depth is bounded by actual visited records,
-- not by the global tree size. This is the concrete visit() recursion.
theorem signed_depth_by_records (G:Scan.Adj T) (A:Holes) (k u d:Nat) :
    ∀ x∈signedCollect G A k u d,x.natAbs≤d+(signedCollect G A k u d).length-1 := by
  induction k generalizing u d with
  | zero=>simp [signedCollect]
  | succ k ih=>
    intro x m
    rw [signedCollect,List.mem_cons] at m
    rw [signedCollect,List.length_cons]
    rcases m with rfl|m
    · cases h:A u <;> simp [h] <;> omega
    · obtain ⟨v,vm,xm⟩:=List.mem_flatMap.mp m
      have q:=ih v (d+1) x xm
      have w: (signedCollect G A k v (d+1)).length≤
          ((G.kids u).flatMap (fun v=>signedCollect G A k v (d+1))).length:=by
        rw [List.length_flatMap]
        exact member_sum _ _ (List.mem_map.mpr ⟨v,vm,rfl⟩)
      omega

theorem signed_pool_depth (G:Scan.Adj T) (A:Holes) (k:Nat) (kids:List Nat) :
    ∀ x∈kids.flatMap (fun v=>signedCollect G A k v 1),
      x.natAbs≤(kids.flatMap (fun v=>signedCollect G A k v 1)).length := by
  intro x m
  obtain ⟨v,vm,xm⟩:=List.mem_flatMap.mp m
  have q:=signed_depth_by_records G A k v 1 x xm
  have w:(signedCollect G A k v 1).length≤(kids.flatMap (fun v=>signedCollect G A k v 1)).length:=by
    rw [List.length_flatMap]
    exact member_sum _ _ (List.mem_map.mpr ⟨v,vm,rfl⟩)
  omega

-- The physical constructor's per-column traversal visits disjoint side
-- branches. Model its budget by the all-vertices front decomposition,
-- not by count of white tokens alone.
def allVertices (T:RootedTree) : Holes:=fun x=>T.vertices.contains x

theorem all_valid (T:RootedTree) : ValidHoles T.cutTree (allVertices T) := by
  intro x hx
  simpa [allVertices] using hx

theorem side_points_sum (s:Nat) (vs:T.valid s) :
    ((List.range' 1 (T.dep s)).map fun i=>(sideHoles T s (allVertices T) i).length).sum≤T.vertices.length := by
  let A:=allVertices T
  have h: (AFHoleGeometry.front T s A).Nodup:=AFHoleGeometry.front_nd vs (all_valid T)
  have l:(AFHoleGeometry.front T s A).length≤T.vertices.length:=by
    apply distinct_length h
    intro x xm
    exact (all_valid T) x ((AFHoleGeometry.front_mem vs (all_valid T)).mp xm).1
  unfold AFHoleGeometry.front at l
  rw [List.length_flatMap] at l
  apply Nat.le_trans (map_sum_mono _ _ (fun i=>(AFHoleGeometry.sites T s A i).length) ?_) l
  intro i im
  unfold AFHoleGeometry.sites
  change (sideHoles T s A i).length≤((if A (ascent T s i) then [ascent T s i] else [])++sideHoles T s A i).length
  rw [List.length_append]
  omega

theorem constructor_directory_bound (G:Scan.Adj T) (C:Nat) (hc:C≤T.vertices.length) :
    (C+3)*(C+3)+20*T.vertices.length+8*(T.vertices.map (fun u=>(G.g u).length)).sum≤
      37*((T.vertices.length+3)*(C+3)) := by
  let N:=T.vertices.length
  have d:=input_adj_degree_sum G
  have h:(C+3)*(C+3)≤(N+3)*(C+3):=Nat.mul_le_mul_right _ (by omega)
  have nle:N≤(N+3)*(C+3):=by
    have a:=Nat.mul_le_mul (show N≤N+3 by omega) (show 1≤C+3 by omega)
    simpa using a
  change (C+3)*(C+3)+20*N+8*(T.vertices.map (fun u=>(G.g u).length)).sum≤37*((N+3)*(C+3))
  omega

-- All visit/price/sort work after rooting is charged to side mass. Each
-- counting-sort span at most 2w+1 follows signed_pool_depth.
def setup (G:Scan.Adj T) (s C:Nat) :=
  (C+3)*(C+3)+20*T.vertices.length+8*(T.vertices.map (fun u=>(G.g u).length)).sum+
  200*T.vertices.length+
  20*((List.range' 1 (T.dep s)).map fun i=>(sideHoles T s (allVertices T) i).length).sum

theorem setup_bound (G:Scan.Adj T) {s:Nat} (vs:T.valid s) (C:Nat) (hc:C≤T.vertices.length) :
    setup G s C≤257*((T.vertices.length+3)*(C+3)) := by
  have a:=constructor_directory_bound G C hc
  have b:=side_points_sum s vs
  have nle:T.vertices.length≤(T.vertices.length+3)*(C+3):=by
    have q:=Nat.mul_le_mul (show T.vertices.length≤T.vertices.length+3 by omega) (show 1≤C+3 by omega)
    simpa using q
  unfold setup
  omega

theorem whole_parameter_charge (G:Scan.Adj T) {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (C:Nat) (hc:C≤T.vertices.length)
    (L:AFSourceLayout.Layout) (shape:L.rows=rows T s A) :
    setup G s C+AFParameterFinalCharge.parameterCharge G s A C L≤
      50000257*((T.vertices.length+3)*(C+3)) := by
  have a:=setup_bound G vs C hc
  have b:=AFParameterFinalCharge.parameter_charge_exact G vs ns va ha nmax C hc L shape
  have c:=Nat.mul_le_mul (show T.vertices.length+1≤T.vertices.length+3 by omega) (show C+1≤C+3 by omega)
  omega

-- The semantic clipped-optimum theorem and causal charge belong to
-- separate layers. This theorem pairs them, but intentionally does not say
-- that the parameterized fast execution preserves all optimal witnesses.
theorem physical_cap_and_model_charge (G:Scan.Adj T) {W:World} {B:Nat}
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes)
    (ha:W.holes W.robot=true) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (shape:L.rows=rows T W.robot W.holes) :
    let C:=OptimalCappedBudget.cap G W
    (SolvesWithin T W B↔OptimalCappedBudget.CappedWitness G W B) ∧
    setup G W.robot C+AFParameterFinalCharge.parameterCharge G W.robot W.holes C L≤
      50000257*((T.vertices.length+3)*(C+3)) := by
  let C:=OptimalCappedBudget.cap G W
  have hc:C≤T.vertices.length := by unfold C OptimalCappedBudget.cap OptimalBlackCap.M;exact Nat.min_le_left _ _
  exact ⟨OptimalCappedBudget.capped_budget_iff G vs ns va ha,whole_parameter_charge G vs ns va ha nmax C hc L shape⟩

#print axioms whole_parameter_charge
#print axioms physical_cap_and_model_charge
#print axioms signed_depth_by_records
#print axioms signed_pool_depth
#print axioms side_points_sum
#print axioms constructor_directory_bound
#print axioms setup_bound
end AFParameterConstructor

