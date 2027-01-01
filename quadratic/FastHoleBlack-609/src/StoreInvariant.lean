import RowStore
namespace P2775Temporal
namespace Scan
variable {K H : Nat} {S : Store} {L : Calls} {k q : RowKey}

def KeyRange (K H : Nat) (k : RowKey) :=
  k.1≤K ∧ -(H:Int)≤k.2.1 ∧ k.2.1≤(K:Int)

theorem key_unique (a : KeyRange K H k) (b : KeyRange K H q) :
    keyId K H k=keyId K H q ↔ k=q := by
  constructor
  · intro e
    unfold KeyRange at a b
    obtain ⟨i,j,w⟩ := addr_inj (by omega) (by omega) (by omega) (by omega) e
    have h : k.2.2=q.2.2 := by
      cases h : k.2.2 <;> cases g : q.2.2 <;> simp_all
    exact Prod.ext j (Prod.ext (by omega) h)
  · rintro rfl; rfl
#print axioms key_unique

def Stored (K H : Nat) (S : Store) (L : Calls) :=
  IndexOK K H S ∧ (∀ k∈S.keys, KeyRange K H k) ∧ S.keys=(liveKeys L.reverse).reverse ∧
  ∀ k, KeyRange K H k → S.read (keyId K H k)=
    compress infCost k.1 (grouped L k.1 k.2.1 k.2.2)

theorem stored_add (ok : Stored K H S L) (t : EntryState) (c : Nat)
    (ht : KeyRange K H (keyOf t)) : Stored K H (storeAdd K H S (t,c)) (L++[(t,c)]) := by
  obtain ⟨idx,all,keys,data⟩ := ok
  refine ⟨index_add idx,?_,?_,?_⟩
  · intro k m
    simp only [storeAdd] at m
    split at m
    · rcases List.mem_append.mp m with v|v
      · exact all _ v
      rw [List.mem_singleton.mp v]; exact ht
    exact all _ m
  · have mem : (S.loc (keyId K H (keyOf t))).isNone=true ↔ keyOf t∉S.keys := by
      constructor
      · intro no m
        obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp m
        rw [(idx _ _).mpr ⟨_,h,rfl⟩] at no
        contradiction
      · intro no
        cases e : S.loc (keyId K H (keyOf t)) with
        | none => rfl
        | some j =>
          obtain ⟨q,h,id⟩ := (idx _ _).mp e
          have mq := List.mem_of_getElem? h
          exact False.elim (no (by rw [← (key_unique (all _ mq) ht).mp id]; exact mq))
    simp only [storeAdd,mem,keys,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,liveKeys,List.mem_reverse]
    split <;> simp_all [liveKeys]
  · intro k hk
    rw [read_add idx,data k hk]
    simp only [key_unique hk ht]
    rcases k with ⟨a,b,h⟩
    simp only [grouped,List.filter_append,List.map_append,compress,List.foldl_append,
      List.filter_cons,List.filter_nil,beq_iff_eq]
    by_cases e : (a,b,h)=keyOf t
    · rw [if_pos e,if_pos e.symm]; simp [← e]
    simp [e,Ne.symm e]
#print axioms stored_add
end Scan
end P2775Temporal
