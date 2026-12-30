import ArithmeticOffer
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

theorem dist_size (T : RootedTree) (x y : Nat) :
    T.cutTree.distance x y≤T.vertices.length := by
  have aux (l : List P2775Tree.Side) : dist l x y≤l.length := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih => rw [dist,List.length_cons,sep]; split <;> omega
  apply Nat.le_trans (aux T.safeCuts)
  rw [RootedTree.safeCuts,List.length_map]
  exact List.length_filter_le _ _
#print axioms dist_size

theorem weighted_size {α : Type} (l : List α) (f : α → Nat) {n : Nat}
    (h : ∀ x, f x≤n) : (l.map f).sum≤l.length*n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h x
    omega
#print axioms weighted_size

theorem group_size (T : RootedTree) (A : Holes) (R : Region) (u m : Nat) :
    (groupChoice T A R u m).fee≤T.vertices.length*T.vertices.length := by
  have cap (B : Holes) (k : Nat) :
      weight (T.cutTree.distance u) ((nearest (T.cutTree.distance u) (points T B R)).take k)
        ≤T.vertices.length*T.vertices.length := by
    apply Nat.le_trans (weighted_size _ _ (dist_size T u))
    apply Nat.mul_le_mul_right
    rw [List.length_take,(nearest_perm _ _).length_eq]
    exact Nat.le_trans (Nat.min_le_right _ _) (List.length_filter_le _ _)
  unfold groupChoice adjustGroup
  split <;> apply cap
#print axioms group_size

theorem adjust_size (T : RootedTree) (A : Holes) (u y m g : Nat) :
    adjustPrice T A u y m g≤2*(T.vertices.length*T.vertices.length) := by
  unfold adjustPrice
  rw [Nat.two_mul]
  exact Nat.add_le_add (group_size _ _ _ _ _) (group_size _ _ _ _ _)
#print axioms adjust_size

theorem fork_size (T : RootedTree) (A : Holes) (u y m g : Nat)
    (hm : m≤T.vertices.countP (limb T u y)) :
    forkPrice T A u y m g≤2*(T.vertices.length*T.vertices.length)+T.vertices.length := by
  have := adjust_size T A u y m g
  have cm := List.countP_le_length (l:=T.vertices) (p:=limb T u y)
  have cv := volume_cap T A (limb T u y)
  unfold forkPrice net
  omega
#print axioms fork_size
end Scan
end P2775Temporal
