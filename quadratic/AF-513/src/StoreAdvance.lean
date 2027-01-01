import StoreInvariant
namespace P2775Temporal
namespace Scan
variable {K H : Nat} {S : Store} {L : Calls}

def InRange (K H : Nat) (L : Calls) := ∀ x∈L, KeyRange K H (keyOf x.1)

theorem stored_fold (h : InRange K H L) :
    Stored K H (L.foldl (storeAdd K H) blank) L := by
  suffices ∀ l : Calls, InRange K H l.reverse →
      Stored K H (l.reverse.foldl (storeAdd K H) blank) l.reverse by
    simpa using this L.reverse (by simpa)
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨?_,by simp [blank],rfl,fun _ _ => rfl⟩
    intro a j
    simp [blank]
  | cons x l ih =>
    rcases x with ⟨t,c⟩
    rw [List.reverse_cons,List.foldl_append]
    intro cap
    exact stored_add (ih (fun _ m => cap _ (List.mem_append_left _ m))) _ _
      (cap _ (List.mem_append_right _ (.head _)))
#print axioms stored_fold

def clearLoc (K H : Nat) (loc : Nat → Option Nat) (keys : List RowKey) :=
  keys.foldl (fun a k i => if i=keyId K H k then none else a i) loc

theorem clear_all (ok : IndexOK K H S) : clearLoc K H S.loc S.keys=blank.loc := by
  have aux (keys : List RowKey) (loc : Nat → Option Nat) (i : Nat) :
      clearLoc K H loc keys i=none ↔ loc i=none ∨ ∃ k∈keys, i=keyId K H k := by
    induction keys generalizing loc with
    | nil => simp [clearLoc]
    | cons x l ih =>
      unfold clearLoc
      rw [List.foldl_cons,← clearLoc,ih]
      by_cases e : i=keyId K H x
      · exact iff_of_true (Or.inl (by simp [e])) (Or.inr ⟨x,.head _,e⟩)
      simp [e,List.mem_cons,or_and_right,exists_or]
  funext i
  apply (aux _ _ _).mpr
  cases h : S.loc i with
  | none => exact .inl rfl
  | some j =>
    obtain ⟨k,m,e⟩ := (ok _ _).mp h
    exact .inr ⟨k,List.mem_of_getElem? m,e.symm⟩
#print axioms clear_all

def emitRows (K H : Nat) (S : Store) : Calls :=
  S.keys.flatMap fun k => (S.read (keyId K H k)).map fun x =>
    (labelState k.1 k.2.1 k.2.2 x,x.2)

theorem emit_spec (ok : Stored K H S L) : emitRows K H S=switchRow L := by
  rw [emitRows,switchRow,← ok.2.2.1,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro k m
  rw [ok.2.2.2 k (ok.2.1 k m)]
  rfl
#print axioms emit_spec
end Scan
end P2775Temporal
