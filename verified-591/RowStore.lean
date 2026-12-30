import EntryBreaks
namespace P2775Temporal
namespace Scan
structure Store where
  keys : List RowKey
  loc : Nat → Option Nat
  data : Nat → List Label

def blank : Store := ⟨[],fun _ => none,fun _ => []⟩
def Store.read (S : Store) (i : Nat) :=
  match S.loc i with
  | none => []
  | some j => S.data j

def storeAdd (K H : Nat) (S : Store) (x : EntryState × Nat) : Store :=
  let k := keyOf x.1
  let i := keyId K H k
  let j := (S.loc i).getD S.keys.length
  ⟨if (S.loc i).isNone then S.keys++[k] else S.keys,
   fun a => if a=i then some j else S.loc a,
   fun b => if b=j then rowAdd infCost k.1 (S.read i) (x.1.a,x.2) else S.data b⟩

def IndexOK (K H : Nat) (S : Store) :=
  ∀ a j, S.loc a=some j ↔ ∃ k, S.keys[j]?=some k ∧ keyId K H k=a

variable {K H : Nat} {S : Store} {x : EntryState × Nat}

theorem index_add (ok : IndexOK K H S) :
    IndexOK K H (storeAdd K H S x) := by
  intro a j
  let k := keyOf x.1
  let i := keyId K H k
  change IndexOK K H S at ok
  unfold storeAdd
  dsimp only
  cases e : S.loc (keyId K H (keyOf x.1)) with
  | some b =>
    simp only [Option.isNone_some,Bool.false_eq_true,if_false,Option.getD_some]
    rw [← ok]
    split
    · subst a; rw [e]
    rfl
  | none =>
    simp only [Option.isNone_none,if_true,Option.getD_none]
    by_cases h : j<S.keys.length
    · rw [List.getElem?_append_left h,← ok]
      split
      · subst a; rw [e]; simp [Nat.ne_of_gt h]
      rfl
    rw [List.getElem?_append_right (by omega)]
    have no : S.loc a≠some j := by
      rw [Ne,ok]
      simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    by_cases eq : j=S.keys.length
    · subst j
      simp [no]
      exact eq_comm
    have far : 1≤j-S.keys.length := by omega
    rw [List.getElem?_eq_none (by simpa using far)]
    split <;> simp [no,Ne.symm eq]
#print axioms index_add

theorem read_add (ok : IndexOK K H S) (a : Nat) :
    (storeAdd K H S x).read a =
    if a=keyId K H (keyOf x.1) then
      rowAdd infCost (keyOf x.1).1 (S.read a) (x.1.a,x.2) else S.read a := by
  by_cases e : a=keyId K H (keyOf x.1)
  · subst a
    simp [Store.read,storeAdd]
  cases h : S.loc a with
  | none => simp [Store.read,storeAdd,e,h]
  | some j =>
    obtain ⟨k,m,rfl⟩ := (ok a j).mp h
    have ne : j≠(S.loc (keyId K H (keyOf x.1))).getD S.keys.length := by
      cases b : S.loc (keyId K H (keyOf x.1)) with
      | none =>
        obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp m
        exact Nat.ne_of_lt lt
      | some l =>
        obtain ⟨q,u,v⟩ := (ok _ _).mp b
        change j≠l
        rintro rfl
        rw [m] at u
        cases u
        contradiction
    simp [Store.read,storeAdd,e,h,ne]
#print axioms read_add
end Scan
end P2775Temporal
