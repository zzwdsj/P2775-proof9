import CallLists
namespace P2775Temporal.Scan
theorem friend_flat {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x∈l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := ih (fun a m => h a (.tail _ m))
    have := h x (.head _)
    omega
#print axioms friend_flat

theorem friend_picks (r : Layer) (rs : List Layer) (t : EntryState) (bit : r.canStop ≤ 1) :
    (picks r rs t).length ≤ 36*(r.side.length+1) := by
  have need : t.need.toNat ≤ 1 := by cases t.need <;> decide
  unfold picks
  refine Nat.le_trans (friend_flat _ _ (18*(r.side.length+1)) ?_) ?_
  · intro d _
    refine Nat.le_trans (friend_flat _ _ (9*(r.side.length+1)) ?_) ?_
    · intro s ms
      rw [List.mem_range] at ms
      refine Nat.le_trans (friend_flat _ _ (3*(r.side.length+1)) ?_) ?_
      · intro x _
        refine Nat.le_trans (friend_flat _ _ (r.side.length+1) ?_) ?_
        · intro y _
          rw [List.length_map]
          unfold mValues
          dsimp only
          split
          · rw [List.length_range']; omega
          · simp
        · rw [List.length_range]
          exact Nat.mul_le_mul_right _ (by omega)
      · rw [List.length_range]
        have := Nat.mul_le_mul_right (3*(r.side.length+1)) (show min t.a (1+s)+1≤3 by omega)
        omega
    · rw [List.length_range]
      have := Nat.mul_le_mul_right (9*(r.side.length+1)) (show r.canStop+1≤2 by omega)
      omega
  · rw [List.length_range]
    have := Nat.mul_le_mul_right (18*(r.side.length+1)) (show t.need.toNat+1≤2 by omega)
    omega
#print axioms friend_picks

theorem friend_station_calls (L : Calls) (B : Nat) (r : Layer) (rs : List Layer)
    (bit : r.canStop ≤ 1) :
    (stationCalls L B r rs).length ≤ L.length*(36*(r.side.length+1)) := by
  apply friend_flat
  rintro ⟨t,c⟩ _
  rw [List.length_map]
  exact Nat.le_trans List.filter_sublist.length_le (friend_picks r rs t bit)
#print axioms friend_station_calls

theorem friend_chain_calls (L : Calls) (B : Nat) (cs rs : List Layer) :
    (chainCalls L B cs rs).length ≤ L.length*(2*(cs.length+1)) := by
  apply friend_flat
  rintro ⟨t,c⟩ _
  dsimp only
  refine Nat.le_trans (friend_flat _ _ (cs.length+1) ?_) ?_
  · intro f _
    rw [List.length_map]
    refine Nat.le_trans List.filter_sublist.length_le ?_
    unfold yValues
    dsimp only
    split
    · rw [List.length_range]; omega
    · simp
  · apply Nat.mul_le_mul_right
    split <;> decide
#print axioms friend_chain_calls
end P2775Temporal.Scan
