import AFParamInputCap
namespace AFParamTotal
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFParamInputCap
abbrev Lab:=P2775Temporal.AFBridge.Label

-- Both the result and the count reference the same model and same cap.
-- Source is the production FastHoleBlack.cpp literal cap, no hidden cap premise.
def answer {T:RootedTree} (G:Scan.Adj T) (W:World) (L:AFSourceLayout.Layout):Int:=
  if W.robot=T.root then 0 else
    finishResult (T.dep W.robot) L.terminal (AFParamFinal.finalLabels G W.robot W.holes (capLiteral G W) L)

def wholeCharge {T:RootedTree} (G:Scan.Adj T) (W:World) (L:AFSourceLayout.Layout):Nat:=
  let C:=capLiteral G W
  AFParameterConstructor.setup G W.robot C+
    if W.robot=T.root then 1 else AFParameterFinalCharge.parameterCharge G W.robot W.holes C L

theorem exact_whole {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:W.robot≠T.root→L.rows=rows T W.robot W.holes):
    resultSpec T W (answer G W L) ∧
    wholeCharge G W L≤50000257*((T.vertices.length+3)*(capLiteral G W+3)):=by
  let C:=capLiteral G W
  have hc:C≤T.vertices.length:=cap_nonneg_le G W
  by_cases same:W.robot=T.root
  · have cost:=AFParameterConstructor.setup_bound G vs C hc
    have p:0<(T.vertices.length+3)*(C+3):=Nat.mul_pos (by omega) (by omega)
    have rt:=root_case_spec vs same va ha
    have re:resultSpec T W 0:=rt
    change resultSpec T W (if W.robot=T.root then 0 else _) ∧
      AFParameterConstructor.setup G W.robot C+(if W.robot=T.root then 1 else _)≤_
    rw [if_pos same,if_pos same]
    dsimp [C] at cost p ⊢
    exact ⟨re,by omega⟩
  · have cc:OptimalCappedBudget.cap G W≤C:=by unfold C;rw [cap_exact G vs same ha];exact Nat.le_refl _
    have re:=AFParamFinalSound.result G vs same va ha nmax L (eq same) C hc cc
    have charge:=AFParameterConstructor.whole_parameter_charge G vs same va ha nmax C hc L (eq same)
    unfold answer wholeCharge
    simp only [same,if_false]
    exact ⟨re,charge⟩

-- A single bound in terms of min(B,H), not merely quadratic. All
-- initialization and post-read constructor accounting are included.
theorem parameter_bound {T:RootedTree} (G:Scan.Adj T) (W:World) (L:AFSourceLayout.Layout)
    (h:wholeCharge G W L≤50000257*((T.vertices.length+3)*(capLiteral G W+3))):
    wholeCharge G W L≤350001799*((T.vertices.length+3)*
      (min (roadBlack T W.robot W.holes) (trueHoles T W.robot W.holes)+1)):=by
  let m:=min (roadBlack T W.robot W.holes) (trueHoles T W.robot W.holes)
  have b:=cap_bound G W
  have c:capLiteral G W+3≤7*(m+1):=by unfold m;omega
  have le:=Nat.mul_le_mul_left (T.vertices.length+3) c
  have q:=Nat.mul_le_mul_left 50000257 le
  have e:50000257*((T.vertices.length+3)*(7*(m+1)))=350001799*((T.vertices.length+3)*(m+1)):=by
    calc
      _=(50000257*7)*((T.vertices.length+3)*(m+1)):=by ac_rfl
      _=_:=rfl
  rw [e] at q
  exact Nat.le_trans h q

theorem exact_parameter_result_time {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:W.robot≠T.root→L.rows=rows T W.robot W.holes):
    resultSpec T W (answer G W L)∧
    wholeCharge G W L≤350001799*((T.vertices.length+3)*
      (min (roadBlack T W.robot W.holes) (trueHoles T W.robot W.holes)+1)):=by
  obtain ⟨a,b⟩:=exact_whole G vs va ha nmax L eq
  exact ⟨a,parameter_bound G W L b⟩

theorem actual_nontrivial {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (nmax:T.vertices.length≤1000):
    ∃ L:AFSourceLayout.Layout,L.rows=rows T W.robot W.holes∧
      resultSpec T W (answer G W L) ∧
      wholeCharge G W L≤350001799*((T.vertices.length+3)*
        (min (roadBlack T W.robot W.holes) (trueHoles T W.robot W.holes)+1)):=by
  obtain ⟨L,eq⟩:=AFSourceLayout.actual_layout vs ns va
  exact ⟨L,eq,exact_parameter_result_time G vs va ha nmax L (fun _=>eq)⟩

theorem actual_root {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (same:W.robot=T.root) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true):
    resultSpec T W 0 ∧
      AFParameterConstructor.setup G W.robot (capLiteral G W)+1≤1800*(T.vertices.length+3):=by
  have re:resultSpec T W 0:=root_case_spec vs same va ha
  have cap:=cap_nonneg_le G W
  have b:=AFParameterConstructor.setup_bound G vs (capLiteral G W) cap
  have zero:roadBlack T W.robot W.holes=0:=by rw [same];exact root_road_black W.holes
  have u:capLiteral G W≤4:=by
    unfold capLiteral
    rw [zero]
    by_cases h:(G.g W.robot).length≤1 <;> simp [h] <;> omega
  have le: (T.vertices.length+3)*(capLiteral G W+3)≤(T.vertices.length+3)*7:=Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_comm (T.vertices.length+3) 7] at le
  exact ⟨re,by omega⟩

#print axioms exact_whole
#print axioms parameter_bound
#print axioms exact_parameter_result_time
#print axioms actual_nontrivial
#print axioms actual_root
end AFParamTotal

