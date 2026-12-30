import FinalIntegrationOwnerLog
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem concat_distinct {α : Type} {l r : List α} (a : l.Nodup) (b : r.Nodup)
    (d : ∀ z∈l, z∉r) : (l++r).Nodup := by
  induction l with
  | nil => exact b
  | cons x xs ih =>
    obtain ⟨f,g⟩ := List.nodup_cons.mp a
    exact List.nodup_cons.mpr ⟨by simpa [f] using d x (.head _),ih g (fun z m => d z (.tail _ m))⟩
#print axioms concat_distinct

theorem actual_distinct (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    ((traceKeys j a).filterMap (selected true)).Nodup := by
  have sub : ∀ z∈actualSeeds j a, z∈j.adj.seeds W.robot := by
    rw [raw_eq j u]
    exact fun _ m => (List.mem_filter.mp m).1
  have e : (traceKeys j a).filterMap (selected true)=actualSeeds j a :=
    (dispatch_eq j (fun _ => []) [] _).2.1
  obtain ⟨nd,eq⟩ := invocation_order (a:=a) j
  rw [e]
  rw [eq] at sub ⊢
  generalize invocations j a=l at nd sub ⊢
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    rw [List.flatMap_cons] at sub ⊢
    apply concat_distinct _ (ih (List.nodup_cons.mp nd).2 (fun z m => sub z (List.mem_append_right _ m)))
    · intro z m h
      obtain ⟨k,mk,hm⟩ := List.mem_flatMap.mp h
      have a := (scope_of m).symm.trans (scope_of hm)
      exact (List.nodup_cons.mp nd).1 (a.symm ▸ mk)
    · by_cases h : ysFor j i=[]
      · rw [h]; exact .nil
      obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ h
      have ok := (seed_site j.adj j.vs j.ns (sub z (List.mem_append_left _ m))).1
      rw [scope_of m] at ok
      rw [ysFor,(original_order ..).2]
      have g := (j.adj.child_list ok).nd
      generalize j.adj.kids (i.center W.robot)=xs at g ⊢
      clear h sub ih nd ok m
      induction xs with
      | nil => exact .nil
      | cons x xs ix =>
        obtain ⟨ne,d⟩ := List.nodup_cons.mp g
        refine List.nodup_cons.mpr ⟨?_,ix d⟩
        intro m
        obtain ⟨y,my,eq⟩ := List.mem_map.mp m
        have q : y=x := by cases i <;> simp [attach] at eq <;> exact eq
        exact ne (q ▸ my)
#print axioms actual_distinct

def sameSeed (x y : Seed) := decide (invocation x=invocation y ∧ tip x=tip y)

theorem same_seed (x y : Seed) : sameSeed x y=true ↔ x=y := by
  cases x <;> cases y <;> simp [sameSeed,invocation,tip,and_assoc]
#print axioms same_seed

-- Lookup returns the prefix of the first occurrence. A skipped probe has no path.
def lookupCall (z : Seed) : List Event → Option (List Event)
  | [] => none
  | e::es => if (selected true e).any (sameSeed z) then some []
      else (lookupCall z es).map (List.cons e)

theorem lookup_cut (z : Seed) (b : Bool) (pre post : List Event)
    (nd : ((pre++.emplace z b::post).filterMap (selected true)).Nodup) :
    lookupCall z (pre++.emplace z b::post)=some pre := by
  induction pre with
  | nil => simp [lookupCall,selected,same_seed]
  | cons e es ih =>
    rw [List.cons_append,lookupCall]
    rw [List.cons_append,List.filterMap_cons] at nd
    cases q : selected true e with
    | none =>
      rw [q] at nd
      simp [ih nd]
    | some y =>
      rw [q] at nd
      obtain ⟨mem,d⟩ := List.nodup_cons.mp nd
      have ne : z≠y := by
        rintro rfl
        exact mem (by simp [List.filterMap_append,selected])
      simp [same_seed,ne,ih d]
#print axioms lookup_cut

theorem lookup_missing (z : Seed) (es : List Event) (h : z∉es.filterMap (selected true)) :
    lookupCall z es=none := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [lookupCall]
    cases q : selected true e <;> simp only [List.filterMap_cons,q,List.mem_cons,not_or] at h
    · simp [ih h]
    · simp [same_seed,h.1,ih h.2]
#print axioms lookup_missing

abbrev References (j : Job T W) :=
  (pre : List Event) → (z : Seed) → {l : List (Fin (liveNodes pre z).length) //
    l.length≤2*((j.adj.kids ((invocation z).center W.robot)).length+1)}

def bindPath (j : Job T W) (a : ForwardTables) (refs : References j) : ProbePath := fun z =>
  match lookupCall z (traceKeys j a) with
  | none => []
  | some pre => operandsAt j pre z (refs pre z).val

theorem bound_path (j : Job T W) (a : ForwardTables) (refs : References j) :
    KeptPath j (bindPath j a refs) := by
  intro z m
  unfold bindPath
  split
  · exact Nat.zero_le _
  · rename_i pre _
    simpa [operandsAt] using (refs pre z).property
#print axioms bound_path

theorem call_bound (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (refs : References j) {pre post : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a=pre++.emplace z b::post) :
    let path := bindPath j a refs z
    path=operandsAt j pre z (refs pre z).val ∧
    (∀ x∈path, ∃ y∈pre.filterMap (selected false), invocation y=invocation z ∧
      x=seedVectors j y ∧ (x.bit,x.yo,x.yf)=j.adj.signature W.holes (tip y)) ∧
    keyEvents (seedVectors j z) path≤signature T.vertices.length ∧
    ((liveNodes pre z++[z]).map fun x => nodeCells (seedVectors j x)).sum≤seenCells j := by
  have nd := actual_distinct j u
  rw [cut] at nd
  have h : bindPath j a refs z=operandsAt j pre z (refs pre z).val := by
    unfold bindPath
    rw [cut,lookup_cut z b pre post nd]
  exact ⟨h,h.symm ▸ probe_path j u cut _ (refs pre z).property⟩
#print axioms call_bound

end P2775Temporal.Scan.FinalIntegration
