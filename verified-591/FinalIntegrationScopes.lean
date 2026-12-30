import FinalIntegrationOrder
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def attempted : Event → Option (Seed × Bool)
  | .note _ => none
  | .emplace z b => some (z,b)

def insertions (key : Seed → TraceFinal.Key) :
    List TraceFinal.Key → List Seed → List (Seed × Bool)
  | _,[] => []
  | ks,z::zs => (z,decide (key z∉ks)) ::
      insertions key (if key z∈ks then ks else key z::ks) zs

theorem attempt_order (key : Seed → TraceFinal.Key) (ks : List TraceFinal.Key) (xs : List Action) :
    (events key ks xs).filterMap attempted=insertions key ks (TraceFinal.seeds xs) := by
  induction xs generalizing ks with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl es => exact ih ks
    | inr z =>
      rw [events,List.filterMap_cons]
      change (z,_)::_=insertions key ks (z::TraceFinal.seeds xs)
      rw [insertions,ih]
#print axioms attempt_order

theorem insert_split (key : Seed → TraceFinal.Key) (ks : List TraceFinal.Key)
    (l r : List Seed) (apart : ∀ x∈l, ∀ y∈r, key x≠key y) :
    insertions key ks (l++r)=insertions key ks l ++ insertions key ks r := by
  have forget (k : TraceFinal.Key) (qs : List TraceFinal.Key) (rest : List TraceFinal.Key)
      (xs : List Seed) (h : ∀ y∈xs, k≠key y) :
      insertions key (qs++k::rest) xs=insertions key (qs++rest) xs := by
    induction xs generalizing qs with
    | nil => rfl
    | cons z zs ih =>
      have ne := Ne.symm (h z (.head _))
      have t := fun y m => h y (List.mem_cons_of_mem z m)
      by_cases a : key z∈qs++rest
      · have b : key z∈qs++k::rest := by simpa [ne] using a
        simp only [insertions,if_pos a,if_pos b,ih qs t,a,b,not_true_eq_false,decide_false,if_true]
      · have b : key z∉qs++k::rest := by simpa [ne] using a
        simp only [insertions,if_neg a,if_neg b,decide_eq_true a,decide_eq_true b]
        exact congrArg (List.cons _) (ih (key z::qs) t)
  induction l generalizing ks with
  | nil => rfl
  | cons z zs ih =>
    rw [List.cons_append,insertions,insertions,List.cons_append,
      ih _ (fun x m => apart x (.tail _ m))]
    split
    · rfl
    · rw [show insertions key (key z::ks) r=insertions key ks r from
        forget _ [] ks r (apart _ (.head _))]
#print axioms insert_split

theorem scope_of {j : Job T W} {i : Invocation} {z : Seed} (m : z∈ysFor j i) :
    invocation z=i := by
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  cases i <;> rfl
#print axioms scope_of

-- Restart with an empty set at each real call, even across a skipped probe.
theorem local_seen (j : Job T W) :
    (traceKeys j a).filterMap attempted=
      (invocations j a).flatMap fun i => insertions (j.adj.seenKey W.holes) [] (ysFor j i) := by
  rw [traceKeys,attempt_order,← actualSeeds,(invocation_order j).2]
  have h := unique_scopes (a:=a) j
  generalize invocations j a=l at h ⊢
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.flatMap_cons,insert_split,ih nd]
    intro x mx y my eq
    obtain ⟨k,mk,hy⟩ := List.mem_flatMap.mp my
    have e : invocation x=invocation y := congrArg Prod.fst eq
    rw [scope_of mx,scope_of hy] at e
    exact ne (e.symm ▸ mk)
#print axioms local_seen
end P2775Temporal.Scan.FinalIntegration
