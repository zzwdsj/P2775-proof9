import DotRushCombined
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- A public per-emplace contract. Positions are relative to the particular
-- invocation, not to the enumeration of all previously inserted nodes.
structure SetLog (j : Job T W) where
  calls : (p : List Event) → (z : Seed) → List (Bool × Fin (liveNodes p z).length)
  limit : ∀ p z, (calls p z).length ≤
    2*(min (liveNodes p z).length (j.adj.kids ((invocation z).center W.robot)).length+1)
  eager : Seed → Bool

def refs (j : Job T W) (r : SetLog j) : References j := fun p z =>
  ⟨(r.calls p z).map Prod.snd, by rw [List.length_map]; have := r.limit p z; omega⟩

def directions (j : Job T W) (a : ForwardTables) (r : SetLog j) (z : Seed) : List (Bool × Vectors) :=
  match lookupCall z (traceKeys j a) with
  | none => []
  | some p => (r.calls p z).map fun (d : Bool × Fin (liveNodes p z).length) => (d.1,seedVectors j ((liveNodes p z).get d.2))

def inserted (j : Job T W) (a : ForwardTables) (z : Seed) : Bool :=
  match lookupCall z (traceKeys j a) with
  | none => false
  | some p => match (traceKeys j a)[p.length]? with
    | some (.emplace _ b) => b
    | _ => false

theorem erasure (j : Job T W) (a : ForwardTables) (r : SetLog j) (z : Seed) :
    (directions j a r z).map Prod.snd=bindPath j a (refs j r) z := by
  unfold directions bindPath
  cases lookupCall z (traceKeys j a) <;> simp [operandsAt,refs,Function.comp_def]
#print axioms erasure

theorem operation (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : SetLog j) {p q : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a=p++.emplace z b::q)
    (ys : List Seed) (rep : ys.Perm (liveNodes p z)) :
    let ds := directions j a r z
    inserted j a z=b ∧
    (b=true ↔ ∀ y∈ys, rushLess (seedVectors j z) (seedVectors j y) ∨
      rushLess (seedVectors j y) (seedVectors j z)) ∧
    ds=(r.calls p z).map (fun d => (d.1,seedVectors j ((liveNodes p z).get d.2))) ∧
    ds.length≤2*(ys.length+1) ∧
    2*payload j z+(ds.map (rushDirected (seedVectors j z))).sum≤4*signature T.vertices.length ∧
    ((ys ++ (if b then [z] else [])).map (payload j)).sum +
      (if !b && r.eager z then payload j z else 0) =
      (ys.map (payload j)).sum + rushCopies b (r.eager z) * payload j z := by
  intro ds
  have nd := actual_distinct j u
  rw [cut] at nd
  have look : lookupCall z (traceKeys j a)=some p := by rw [cut,lookup_cut z b p q nd]
  have lim := r.limit p z
  have h : (r.calls p z).length≤2*((liveNodes p z).length+1) := by omega
  refine ⟨?_,rushEmplace j cut ys (fun _ => rep.mem_iff),?_,?_,?_,
    (rushOwnership j u cut ys rep (r.eager z)).2.2⟩
  · simp [inserted,look,cut,lookup_cut z b p q nd]
  · simp only [ds,directions,look]
  · simpa only [ds,directions,look,List.length_map,rep.length_eq] using h
  · simpa only [ds,directions,look] using rushCutCost j u cut (r.calls p z) h
#print axioms operation

-- Count eager rejects twice (birth and destruction), lazy rejects zero.
-- Successful nodes pay for final destruction here, irrespective of release order.
def keySpend (j : Job T W) (a : ForwardTables) (r : SetLog j) :=
  ((actualSeeds j a).map fun z =>
    (if inserted j a z || r.eager z then 2*payload j z else 0) +
    ((directions j a r z).map (rushDirected (seedVectors j z))).sum).sum

theorem key_bound (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (r : SetLog j) :
    keySpend j a r ≤ 4*keyTotal j (bindPath j a (refs j r)) := by
  apply Nat.le_trans _ (rushAttemptBill j u (refs j r) (directions j a r)
    (fun z _ => erasure j a r z))
  unfold keySpend
  induction actualSeeds j a with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    split <;> omega
#print axioms key_bound

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
