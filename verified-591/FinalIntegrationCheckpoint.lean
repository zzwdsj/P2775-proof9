import FinalIntegrationProbes
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- The copy passed to prefix has the original order. Only the sorted
-- result, the generated prefix sums, and the capacities are identified.
def SortedCopy (j : Job T W) (a : ForwardTables) (r : Layer) :=
  let src := (sideTrace j a r.idx).filterMap (depth W.holes)
  src.Perm r.side ∧ ordered src=r.side ∧ ordered r.side=r.side ∧
  cppPrefix src=cppPrefix r.side ∧ prefixLive src.length=prefixLive r.side.length ∧
  prefixCharge src.length=prefixCharge r.side.length

theorem sorted_copy (j : Job T W) (a : ForwardTables) {r : Layer}
    (m : r∈rows T W.robot W.holes) : SortedCopy j a r := by
  obtain ⟨i,lo,hi,rfl⟩ := row_mem.mp m
  let src := (sideTrace j a i).filterMap (depth W.holes)
  have e : ordered src=(row T W.robot W.holes i).side := by
    unfold src
    rw [(side_eq j a i hi).2]
    exact congrArg Layer.side (j.adj.cpp_layer j.vs (fun _ _ => rfl) hi W.holes)
  have p : src.Perm (row T W.robot W.holes i).side := by
    rw [← e]
    exact (nearest_perm id src).symm
  exact ⟨p,e,(ordered_perm p).symm.trans e,congrArg (fun xs => running xs 0) (ordered_perm p),
    congrArg prefixLive p.length_eq,congrArg prefixCharge p.length_eq⟩
#print axioms sorted_copy

def ScopeEvidence (j : Job T W) (a : ForwardTables) :=
  (invocations j a).Nodup ∧ actualSeeds j a=(invocations j a).flatMap (ysFor j) ∧
  (traceKeys j a).filterMap attempted=
    (invocations j a).flatMap (fun i => insertions (j.adj.seenKey W.holes) [] (ysFor j i)) ∧
  (∀ r∈rows T W.robot W.holes, SortedCopy j a r) ∧
  ∀ pre post z b, traceKeys j a=pre++.emplace z b::post →
    (b=true ↔ ∀ y∈liveNodes pre z, j.adj.signature W.holes (tip y)≠j.adj.signature W.holes (tip z)) ∧
    ∀ refs : List (Fin (liveNodes pre z).length),
      refs.length≤2*((j.adj.kids ((invocation z).center W.robot)).length+1) →
      let vs := operandsAt j pre z refs
      (∀ x∈vs, ∃ y∈pre.filterMap (selected false), invocation y=invocation z ∧
        x=seedVectors j y ∧ (x.bit,x.yo,x.yf)=j.adj.signature W.holes (tip y)) ∧
      keyEvents (seedVectors j z) vs≤signature T.vertices.length ∧
      ((liveNodes pre z++[z]).map fun x => nodeCells (seedVectors j x)).sum≤seenCells j

theorem scope_evidence (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    ScopeEvidence j a :=
  ⟨unique_scopes j,(invocation_order j).2,local_seen j,fun _ m => sorted_copy j a m,
    fun _ _ _ _ cut => ⟨insertion_result j cut,probe_path j u cut⟩⟩
#print axioms scope_evidence

theorem verified_checkpoint (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧
      (∀ l w s, Executes b zeroed l w s → l=es ∧ w=v ∧ s=out) ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      out=(match b.numeric with
        | none => "No solution!\n"
        | some c => toString (c:Int) ++ "\n") ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b ∧ Initial I W ∧ Branch b es v out ∧ FullDP b es ∧
      (∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t),
        let j := b.job f ne
        ScopeEvidence j (I.tables (line I W) W.holes) ∧
        ∀ x∈j.adj.kids W.robot,
          let z := endpoint j.adj W.robot x
          XorSafe I z.node W.robot z.path ∧
          (chainOps j.adj.g W.holes (decide (3≤(j.adj.g z.node).length)) W.robot ⟨0,0,0⟩
            (z.path++[z.node])).filterMap hAccess=
            z.path++(if 3≤(j.adj.g z.node).length then [z.node] else [])) ∧
      (∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t),
        let t := I.tables (line I W) W.holes
        let j := b.job f ne
        ∀ d∈order j t zeroed, ∀ v∈segments j t d,
          Replay t I.tree.vertices.length (t.count targets 1) (t.count holes 1) v) := by
  obtain ⟨es,v,out,run,uniq,code,val,printed,withinB,no,safe,early,branch,replay⟩ := verified_model b
  refine ⟨es,v,out,run,uniq,code,val,printed,withinB,no,safe,early,branch,whole_capacity b run,?_,replay⟩
  intro f ne j
  refine ⟨scope_evidence j (I.located b.start (I.path_spec b.start) W.holes),?_⟩
  intro x mem
  have h := deep_order j mem
  exact ⟨follow_xor b h.1 b.start,h.2.2.2.2⟩
#print axioms verified_checkpoint
end P2775Temporal.Scan.FinalIntegration
