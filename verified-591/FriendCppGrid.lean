import FriendCppRear
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged
variable {T : RootedTree} {W : World}
theorem take_count (p : Nat → Bool) (n M : Nat) (limit : ∀ z, p z=true → z<M) :
    ((List.range n).takeWhile p).length≤M := by
  have yes (l : List Nat) : ∀ x∈l.takeWhile p, p x=true := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.takeWhile_cons]
      split
      · rename_i hx
        intro a ha
        rcases List.mem_cons.mp ha with rfl|m
        · exact hx
        · exact ih _ m
      · simp
  have h := distinct_length (w:=List.range M)
    ((List.takeWhile_sublist (l:=List.range n) p).nodup List.nodup_range)
    (fun x m => List.mem_range.mpr (limit x (yes _ x m)))
  simpa using h
#print axioms take_count

theorem grid_tests (d : Grid) (M B : Nat) (rs : List Layer) :
    (d.as.takeWhile (d.outer M B)).length+1≤M+1 ∧
    (∀ a, (d.ls.takeWhile (d.inner M B rs a)).length+1≤M-a+1) ∧
    (d.loop M B rs).length≤M*M := by
  have a : (d.as.takeWhile (d.outer M B)).length≤M :=
    take_count _ _ _ (by intro i h; simp [Grid.outer] at h; exact h.1)
  have b (i : Nat) : (d.ls.takeWhile (d.inner M B rs i)).length≤M-i :=
    take_count _ _ _ (by intro z h; simp [Grid.inner] at h; omega)
  refine ⟨by omega,fun i => Nat.succ_le_succ (b i),?_⟩
  unfold Grid.loop
  split
  · simp
  refine Nat.le_trans List.filter_sublist.length_le
    (Nat.le_trans (friend_flat _ _ M ?_) (Nat.mul_le_mul_right M a))
  intro i _
  rw [List.length_map]
  exact Nat.le_trans (b i) (Nat.sub_le _ _)
#print axioms grid_tests

theorem process_count (j : Job T W) (B : Nat) (x : Ticket) :
    (j.adj.process W.robot W.holes B x).length≤25*(T.vertices.length*T.vertices.length) := by
  let n := T.vertices.length
  have width : initWidth T W.robot W.holes ≤ n := by
    have := (capacity_totals j.vs j.va).1
    unfold initWidth n
    omega
  unfold Adj.process
  split
  · simp
  unfold Adj.paymentsFor
  dsimp only
  refine Nat.le_trans (friend_flat _ _ (5*(n*n)) ?_) ?_
  · intro r _
    refine Nat.le_trans (friend_flat _ _ (n*n) ?_) (Nat.le_refl _)
    intro z _
    split
    · exact Nat.le_trans (grid_tests _ _ _ _).2.2 (Nat.mul_le_mul width width)
    · simp
  · change 5*(5*(n*n))≤25*(n*n)
    omega
#print axioms process_count

theorem offers_count (j : Job T W) (B : Nat) :
    let G := j.adj
    let s := W.robot
    let A := W.holes
    let n := T.vertices.length
    ((G.kept A s).flatMap fun z => (G.countedTickets s A z).flatMap (G.process s A B)).length
      ≤ 3*n*(25*(n*n)) := by
  intro G s A n
  rw [← List.flatMap_assoc]
  exact Nat.le_trans (friend_flat _ _ _ (fun x _ => process_count j B x))
    (Nat.mul_le_mul_right _ (ticket_total j))
#print axioms offers_count
end P2775Temporal.Scan.Phys
