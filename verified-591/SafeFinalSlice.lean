import Std
namespace P2775Temporal.Scan.Phys

def DepthVec (v : List Nat) (limit : Nat) :=
  v.length ≤ 999 ∧ ∀ x ∈ v, x ≤ limit

def SliceOK (v : List Nat) (k limit : Nat) :=
  k ≤ v.length ∧ (v.take k).sum ≤ k * limit ∧
  ∀ i < k, ∃ x, v[i]? = some x ∧ x ≤ limit ∧
    (v.take i).sum + x = (v.take (i+1)).sum ∧ (v.take i).sum + x ≤ k * limit

theorem slice_ok {v : List Nat} {k limit : Nat} (h : DepthVec v limit)
    (hk : k ≤ v.length) : SliceOK v k limit := by
  have snoc (l : List Nat) (x : Nat) : (l++[x]).sum = l.sum+x := by
    induction l <;> simp_all only [List.nil_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,List.cons_append,Nat.add_assoc]
  have bound (i : Nat) : (v.take i).sum ≤ i * limit := by
    induction i with
    | zero => simp
    | succ i ih =>
      by_cases e : i < v.length
      · rw [List.take_succ_eq_append_getElem e, snoc, Nat.succ_mul]
        exact Nat.add_le_add ih (h.2 _ (List.getElem_mem e))
      · rw [List.take_of_length_le (by omega : v.length ≤ i+1)]
        rw [List.take_of_length_le (by omega : v.length ≤ i)] at ih
        rw [Nat.succ_mul]; omega
  refine ⟨hk,bound k,?_⟩
  intro i hi
  have e : i < v.length := by omega
  refine ⟨v[i],List.getElem?_eq_getElem e,h.2 _ (List.getElem_mem e),?_,?_⟩
  · rw [List.take_succ_eq_append_getElem e,snoc]
  · have b := Nat.le_trans (bound (i+1)) (Nat.mul_le_mul_right limit hi)
    rw [List.take_succ_eq_append_getElem e,snoc] at b; exact b
#print axioms slice_ok
end P2775Temporal.Scan.Phys

