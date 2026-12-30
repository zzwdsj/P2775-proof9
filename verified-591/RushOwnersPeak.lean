import RushOwnersFlow
namespace P2775Temporal.Scan.FinalIntegration.RushOwners
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def allocated : NodeOp → Option Seed
  | .alloc z => some z
  | _ => none

theorem allocations (j : Job T W) (i : Invocation) (p l : List Event) :
    (nodeTape j i p l).filterMap allocated=scopeSeeds i l := by
  have frees (xs : List Seed) : (xs.map NodeOp.free).filterMap allocated=[] := by
    induction xs <;> simp_all [allocated]
  have block (q : List Event) (z : Seed) (b : Bool) :
      (nodeBlock j q z b).filterMap allocated=[z] := by
    have cmp (xs : List (Fin (liveNodes q z).length)) :
        (xs.map fun k => NodeOp.compare z ((liveNodes q z).get k)).filterMap allocated=[] := by
      induction xs <;> simp_all only [List.map_cons,List.map_nil,List.filterMap_cons,
        List.filterMap_nil,allocated]
    cases b <;> simp [nodeBlock,allocated,cmp]
  induction l generalizing p with
  | nil => exact frees _
  | cons e l ih =>
    cases e with
    | note => exact ih _
    | emplace z b =>
      by_cases h : invocation z=i <;> cases b <;>
        simp [nodeTape,h,block,ih,scopeSeeds,selected]
#print axioms allocations

def weight (j : Job T W) (zs : List Seed) :=
  (zs.map fun z => nodeCells (seedVectors j z)).sum

theorem credit (j : Job T W) {s l t} (run : NodeRun j s l t) :
    nodeUse j t≤nodeUse j s+weight j (l.filterMap allocated) := by
  induction run with
  | nil => simp [weight]
  | step _ a _ ih =>
    cases a <;> simp [allocated,nodeUse,weight,sum_append] at ih ⊢ <;> omega
#print axioms credit

theorem all_nodes (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) (pre post : List Piece) (m : Invocation → NodeState)
    (complete : ∀ i, (pre++post).flatMap (nodes i)=seenTrace j a i)
    (ok : ∀ i∈invocations j a, NodeRun j ([],none) (pre.flatMap (nodes i)) (m i)) :
    ((invocations j a).map fun i => nodeUse j (m i)).sum≤seenCells j := by
  have bound (i : Invocation) (h : i∈invocations j a) :
      nodeUse j (m i)≤weight j (ysFor j i) := by
    have eq := congrArg (List.filterMap allocated) (complete i)
    simp only [List.flatMap_append,List.filterMap_append,seenTrace,allocations,
      scope_filter j a i h] at eq
    have c := credit j (ok i h)
    rw [← eq,weight,List.map_append,sum_append]
    change nodeUse j (m i)≤0+_ at c
    exact Nat.le_trans (by simpa only [Nat.zero_add,weight] using c) (Nat.le_add_right _ _)
  have sub : (actualSeeds j a).Sublist (j.adj.seeds W.robot) := by
    rw [raw_eq j u]
    exact List.filter_sublist
  apply Nat.le_trans _ ((seen_store j).2 _ sub)
  rw [(invocation_order j).2]
  generalize invocations j a=xs at bound ⊢
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,sum_append]
    exact Nat.add_le_add (bound _ (.head _)) (ih fun k h => bound k (.tail _ h))
#print axioms all_nodes

theorem enlarge {K L : Nat} {s t xs} (h : Scope K s xs t) (le : K≤L) :
    Scope L s xs t := by
  induction h with
  | nil f => exact .nil (Nat.le_trans f le)
  | step o _ ih =>
    refine .step ?_ ih
    cases o with
    | make x n h => exact .make _ _ (Nat.le_trans h le)
    | grow x v n cap h a => exact .grow _ _ _ _ (Nat.le_trans h le) a
    | below x v y w n cap h b a => exact .below _ _ _ _ _ _ (Nat.le_trans h le) b a
    | sort x v h => exact .sort _ _ (Nat.le_trans h le)
    | give x y v h => exact .give _ _ _ (Nat.le_trans h le)
    | drop x v h a => exact .drop _ _ (Nat.le_trans h le) a
    | popArg x v w h a => exact .popArg _ _ _ (Nat.le_trans h le) a
    | bump h => exact .bump (Nat.le_trans h le)
    | shift h => exact .shift (Nat.le_trans h le)
    | test n h => exact .test _ (Nat.le_trans h le)
#print axioms enlarge

theorem tickets_scope (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) (xs : List Ticket) (ok : ∀ x∈xs, x∈tickets j ∧ x.1≤B) :
    (xs.flatMap (actualTape j B))=xs.flatMap (ticketTape j B) ∧
    ∃ site K, here j a site ∧ branchSpace T.vertices.length+K≤localCells j a site ∧
      Scope K [] (xs.flatMap (actualTape j B)) [] := by
  induction xs with
  | nil =>
    refine ⟨rfl,.fork,0,trivial,?_,.nil (Nat.zero_le _)⟩
    simp only [localCells,forkSpace,branchSpace]; omega
  | cons x xs ih =>
    obtain ⟨m,b⟩ := ok x (.head _)
    obtain ⟨s,K,h,c,r,_⟩ := ticket_scope j u B m b
    obtain ⟨e,t,L,g,d,w⟩ := ih fun y z => ok y (.tail _ z)
    have z : actualTape j B x=ticketTape j B x := by
      rw [ticketTape,if_neg (Nat.not_lt.mpr b)]; rfl
    rw [List.flatMap_cons,List.flatMap_cons,z]
    refine ⟨by rw [e],?_⟩
    by_cases v : K≤L
    · exact ⟨t,L,g,d,(enlarge r v).join w⟩
    · exact ⟨s,K,h,c,r.join (enlarge w (by omega))⟩
#print axioms tickets_scope

end P2775Temporal.Scan.FinalIntegration.RushOwners
