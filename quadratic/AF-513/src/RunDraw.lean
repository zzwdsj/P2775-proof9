import RowDraw
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

inductive Replay (T : RootedTree) (s : Nat) (A : Holes) :
    EntryState → List Layer → List Receipt → Nat → Prop where
  | nil {t} : Done t → Replay T s A t [] [] 0
  | cons {t} {e : Receipt} {rs es n} : Legal e.layer t e.pick → Drawn T s A t e →
      Replay T s A (out e.layer t e.pick) rs es n →
      Replay T s A t (e.layer::rs) (e::es)
        (localFee e.layer e.pick + cut (out e.layer t e.pick) + n)

variable {es : List Receipt} {e : Receipt}

theorem replay_exists (vs : T.valid s) (va : ValidHoles T.cutTree A)
    (h : Run t rs n) (sub : rs ⊆ rows T s A) :
    ∃ es, Replay T s A t rs es n := by
  induction h with
  | nil d => exact ⟨[],.nil d⟩
  | @cons t r p rs n leg _ ih =>
    obtain ⟨i,lo,hi,rfl⟩ := row_mem.mp (sub (.head _))
    obtain ⟨U,D,dr⟩ := row_draw vs va lo hi leg
    obtain ⟨es,h⟩ := ih (fun _ m => sub (.tail _ m))
    exact ⟨_,.cons leg dr h⟩
#print axioms replay_exists

theorem Replay.run (g : Replay T s A t rs es n) : Run t rs n := by
  induction g with
  | nil d => exact .nil d
  | cons h _ _ ih => exact .cons h ih
#print axioms Replay.run

theorem Replay.layers (g : Replay T s A t rs es n) : es.map Receipt.layer=rs := by
  induction g with
  | nil => rfl
  | cons _ _ _ ih => rw [List.map_cons,ih]
#print axioms Replay.layers

theorem Replay.once (g : Replay T s A t rs es n) :
    (es.flatMap Receipt.give).length=t.need.toNat ∧
    weight (radial T s) (es.flatMap Receipt.supply)+charge T s (es.flatMap Receipt.give)=
      (es.map fun e => raw e.layer e.pick).sum := by
  induction g with
  | nil d => simp [charge,weight,d.2.2.2]
  | cons h dr _ ih =>
    have := h.balance.2
    have := dr.count
    have eq := dr.price
    unfold charge at *
    simp only [List.flatMap_cons,List.length_append,weight_append,List.map_cons,List.sum_cons]
    exact ⟨by omega,by omega⟩
#print axioms Replay.once

theorem Replay.available (g : Replay T s A t rs es n) :
    (∀ x∈es.flatMap Receipt.give, A x=true) ∧
    (∀ x∈es.flatMap Receipt.supply, A x=true ∨ (x=T.par s ∧ t.need=true)) := by
  induction g with
  | nil => simp
  | cons h dr _ ih =>
    constructor
    · intro x m
      rw [List.flatMap_cons] at m
      rcases List.mem_append.mp m with a|a
      · exact dr.real _ a
      · exact ih.1 _ a
    · intro x m
      rw [List.flatMap_cons] at m
      rcases List.mem_append.mp m with a|a
      · exact (dr.available x a).imp_right fun e => ⟨e.1,e.2.2⟩
      · exact (ih.2 x a).imp_right fun e => ⟨e.1,(Bool.and_eq_true _ _ |>.mp e.2).1⟩
#print axioms Replay.available

def names (es : List Receipt) := es.flatMap Receipt.supply++es.flatMap Receipt.give

theorem Replay.locate (g : Replay T s A t rs es n) (m : x∈names es) :
    level T s x∈rs.map Layer.idx := by
  induction g with
  | nil _ => simp [names] at m
  | @cons t e rs es n _ dr _ ih =>
    have mem : x∈e.supply++e.give ∨ x∈names es := by
      simp only [names,List.flatMap_cons,List.mem_append] at m ⊢
      exact m.elim (fun a => a.elim (fun b => .inl (.inl b)) (fun b => .inr (.inl b)))
        (fun a => a.elim (fun b => .inl (.inr b)) (fun b => .inr (.inr b)))
    rcases mem with hx|hx
    · exact List.mem_cons.mpr (.inl (dr.whereAt x hx))
    · exact .tail _ (ih hx)
#print axioms Replay.locate

theorem Replay.distinct (g : Replay T s A t rs es n) (nd : (rs.map Layer.idx).Nodup) :
    (names es).Nodup := by
  induction g with
  | nil => exact .nil
  | @cons t e rs es n _ dr tail ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    have p : (names (e::es)).Perm ((e.supply++e.give)++names es) := by
      simp only [names,List.flatMap_cons,List.append_assoc]
      exact (List.perm_append_comm_assoc _ _ _).append_left _
    refine p.nodup_iff.mpr (nodup_append_iff.mpr ⟨dr.unique,ih nd',?_⟩)
    intro x hx y hy eq
    subst y
    exact no ((dr.whereAt _ hx) ▸ tail.locate hy)
#print axioms Replay.distinct

end Scan
end P2775Temporal
