import RushContractsOrder
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
variable {T : RootedTree} {W : World} {a : ForwardTables}

-- Any preorder representing the same set of live keys suffices. No height hypothesis.
def rushKey (j : Job T W) (z : Seed) := triple (seedVectors j z)

theorem rushLookup (j : Job T W) {p q : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a=p++.emplace z b::q) (xs : List Seed)
    (rep : ∀ k, k ∈ xs.map (rushKey j) ↔ k ∈ (liveNodes p z).map (rushKey j)) :
    let r := descend (rushKey j) (rushKey j z) xs.length xs
    (r.2=none ↔ b=true) ∧ r.1.Sublist xs ∧
    (∀ y, r.2=some y → y∈xs ∧ rushKey j z=rushKey j y) := by
  obtain ⟨sub,miss,hit⟩ := descent (rushKey j) (rushKey j z) xs.length xs (Nat.le_refl _)
  refine ⟨?_,sub,?_⟩
  · rw [miss,insertion_result j cut]
    constructor
    · intro h y m e
      have t : rushKey j z ∈ (liveNodes p z).map (rushKey j) := List.mem_map.mpr ⟨y,m,e⟩
      obtain ⟨v,mv,ev⟩ := List.mem_map.mp ((rep _).mpr t)
      exact h v mv ev.symm
    · intro h y m e
      have t : rushKey j z ∈ xs.map (rushKey j) := List.mem_map.mpr ⟨y,m,e.symm⟩
      obtain ⟨v,mv,ev⟩ := List.mem_map.mp ((rep _).mp t)
      exact h v mv ev
  · intro y eq
    obtain ⟨l,le,he,_⟩ := hit y eq
    exact ⟨sub.subset (by rw [le]; simp),he⟩
#print axioms rushLookup

theorem rushPermSum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ik => exact ih.trans ik
#print axioms rushPermSum

-- Keep the same actual node identities. The order of freeing them can be chosen independently.
theorem rushFreePerm (j : Job T W) (xs ys : List Seed) (perm : ys.Perm xs)
    (fit : nodeUse j (xs,none) ≤ seenCells j) :
    NodeRun j (ys,none) (ys.map NodeOp.free) ([],none) ∧
    ((ys.map NodeOp.free).map (nodeWork j)).sum=(xs.map (payload j)).sum ∧
    ∀ p q, ys=p++q → nodeUse j (q,none) ≤ seenCells j ∧
      ((p.map (payload j)).sum+(q.map (payload j)).sum=(xs.map (payload j)).sum) := by
  have cap : nodeUse j (ys,none) ≤ seenCells j := by
    simp only [nodeUse,Option.toList,List.append_nil] at fit ⊢
    rw [rushPermSum (perm.map (fun x => nodeCells (seedVectors j x)))]
    exact fit
  obtain ⟨run,_,fee⟩ := release_seen j ys cap
  have eq := rushPermSum (perm.map (payload j))
  refine ⟨run,fee.trans eq,?_⟩
  intro p q e
  rw [e,List.map_append,sum_append] at eq
  refine ⟨?_,eq⟩
  rw [e] at cap
  simp only [nodeUse,Option.toList,List.append_nil,List.map_append,sum_append] at cap ⊢
  omega
#print axioms rushFreePerm

-- Per-attempt storage accounting allows delayed construction on duplicate rejection.
def rushCopies (b eager : Bool) := if b || eager then 1 else 0

theorem rushOwnership (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {p q : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=p++.emplace z b::q)
    (ys : List Seed) (rep : ys.Perm (liveNodes p z)) (eager : Bool) :
    let after := ys ++ (if b then [z] else [])
    let tmp := if b || eager then some z else none
    nodeUse j (ys,tmp) ≤ seenCells j ∧ nodeUse j (after,none) ≤ seenCells j ∧
    (after.map (payload j)).sum + (if !b && eager then payload j z else 0) =
      (ys.map (payload j)).sum + rushCopies b eager * payload j z := by
  have cap := (emplace_space j u p q z b cut (fun _ => []) (fun _ _ => Nat.zero_le _)).2.1
  change ((liveNodes p z ++ [z]).map _).sum ≤ _ at cap
  rw [List.map_append,sum_append,← rushPermSum (rep.map (fun x => nodeCells (seedVectors j x)))] at cap
  cases b <;> cases eager <;> simp [nodeUse,rushCopies,sum_append] at cap ⊢ <;> omega
#print axioms rushOwnership

end P2775Temporal.Scan.FinalIntegration
