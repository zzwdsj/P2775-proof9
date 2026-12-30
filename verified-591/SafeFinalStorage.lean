import SafeFinalFlow
namespace P2775Temporal.Scan.Phys

variable {n K H j B : Nat} {a : ForwardTables} {rs : List Layer} {L : Calls}

theorem keys_grow (K H : Nat) (s : Store) (xs : Calls) :
    s.keys.length ≤ (xs.foldl (storeAdd K H) s).keys.length := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    apply Nat.le_trans _ (ih (storeAdd K H s x))
    simp only [storeAdd]
    split <;> simp
#print axioms keys_grow

def PrefixStore (a : ForwardTables) (K H j B : Nat) (rs : List Layer) (L : Calls) :=
  (∀ init, ActivePrefix init a K H j B rs L) ∧
  let s := (cppSaved B rs L).foldl (storeAdd K H) blank
  s.keys.length ≤ 4000000 ∧
  (∀ id z, s.loc id=some z → Index z s.keys.length) ∧
  (∀ id, s.loc id=none → Index s.keys.length (s.keys.length+1)) ∧
  (∀ k∈s.keys, keyId K H k < 2*(K+1)*(K+H+1)) ∧
  ∃ buf, Writes (some (0,0)) K H (cppSaved B rs L) s buf ∧ ∀ i, Defined (buf i).v

theorem prefix_store (w : Written n K H (cppSaved B rs L)) (k : Nat)
    (hist : ∀ init, ActivePrefix init a K H j B rs (L.take k)) :
    PrefixStore a K H j B rs (L.take k) := by
  let s := (cppSaved B rs (L.take k)).foldl (storeAdd K H) blank
  have cap : s.keys.length ≤ 4000000 := by
    have h := w.2.1
    rw [← List.take_append_drop k L] at h
    simp only [cppSaved,List.filter_append,List.map_append,List.foldl_append] at h
    exact Nat.le_trans (keys_grow K H s _) h
  obtain ⟨buf,_,wr,st,_,_,_⟩ := hist (some (0,0))
  refine ⟨hist,cap,?_,?_,?_,buf,wr,initialized wr⟩
  · intro id z e
    obtain ⟨x,h,_⟩ := (st.1 id z).mp e
    have lt : z < s.keys.length := List.getElem?_eq_some_iff.mp h |>.choose
    change Index z s.keys.length
    unfold Index; omega
  · intro id _
    change Index s.keys.length (s.keys.length+1)
    unfold Index; omega
  · intro x m
    have key := st.2.1 x m
    have bit : x.2.2.toNat < 2 := by cases x.2.2 <;> decide
    unfold KeyRange at key
    exact addr_bound bit (by omega) (by omega)
#print axioms prefix_store
end P2775Temporal.Scan.Phys
