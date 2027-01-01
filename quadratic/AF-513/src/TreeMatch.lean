import LineGeometry
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {M D : PairList Nat} {xs ys : List Nat}

def OnAxis (T : RootedTree) (s : Nat) (xs : List Nat) := ∀ x∈xs, 0<level T s x
def estimate (T : RootedTree) (s : Nat) (xs ys : List Nat) :=
  weight (radial T s) xs + weight (radial T s) ys + lineBill (level T s) xs ys (T.dep s)

theorem tree_lower (vs : T.valid s) (a : OnAxis T s (src M)) (b : OnAxis T s (dst M))
    (tip : ∀ z∈dst M, radial T s z≤1) :
    estimate T s (src M) (dst M) ≤ cost T.cutTree.distance M + cost (rebate T s) M := by
  unfold estimate
  have le := line_lower (level T s) M (T.dep s)
  apply Nat.le_trans (Nat.add_le_add_left le _)
  clear le
  induction M with
  | nil => simp [src,dst,cost,weight]
  | cons e M ih =>
    obtain ⟨x,z⟩ := e
    have l := pair_lower vs (a x (.head _)) (b z (.head _)) (tip z (.head _))
    have r := ih (fun w m => a w (.tail _ m)) (fun w m => b w (.tail _ m))
      (fun w m => tip w (.tail _ m))
    unfold horizontal at l
    simp only [src,dst,weight,List.map_cons,List.sum_cons,cost] at r ⊢
    omega
#print axioms tree_lower

theorem tree_upper (vs : T.valid s) (a : OnAxis T s (src M)) (b : OnAxis T s (dst M)) :
    cost T.cutTree.distance M ≤ weight (radial T s) (src M) + weight (radial T s) (dst M)
      + cost (horizontal T s) M := by
  induction M with
  | nil => simp [src,dst,cost,weight]
  | cons e M ih =>
    obtain ⟨x,z⟩ := e
    have l := pair_upper vs (a x (.head _)) (b z (.head _))
    have r := ih (fun w m => a w (.tail _ m)) (fun w m => b w (.tail _ m))
    simp only [src,dst,weight,List.map_cons,List.sum_cons,cost] at r ⊢
    omega
#print axioms tree_upper

theorem direct_sum (h : ∀ e∈D, T.cutTree.distance e.1 e.2+2=radial T s e.1+radial T s e.2) :
    cost T.cutTree.distance D + 2*D.length = weight (radial T s) (src D)+weight (radial T s) (dst D) := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,z⟩ := e
    have one := h _ (.head _)
    have r := ih (fun w m => h w (.tail _ m))
    simp only [src,dst,weight,List.map_cons,List.sum_cons,cost,List.length_cons] at one r ⊢
    omega
#print axioms direct_sum

theorem tree_match (vs : T.valid s) (a : OnAxis T s xs) (b : OnAxis T s ys)
    (len : xs.length=ys.length) (agree : ∀ e∈D, level T s e.1=level T s e.2)
    (direct : ∀ e∈D, T.cutTree.distance e.1 e.2+2=radial T s e.1+radial T s e.2) :
    ∃ M, (src M).Perm xs ∧ (dst M).Perm ys ∧ OrderedPairs (level T s) M ∧
      cost T.cutTree.distance D + cost T.cutTree.distance M + 2*D.length ≤
        estimate T s (src D++xs) (dst D++ys) := by
  obtain ⟨M,hs,hd,o,eq⟩ := line_reserve D agree len
  have bound := tree_upper vs (M:=M) (fun w m => a w (hs.mem_iff.mp m))
    (fun w m => b w (hd.mem_iff.mp m))
  have fixed := direct_sum direct
  have u : weight (radial T s) (src M)=weight (radial T s) xs := weight_perm hs _
  have v : weight (radial T s) (dst M)=weight (radial T s) ys := weight_perm hd _
  unfold horizontal at bound
  rw [u,v,eq] at bound
  refine ⟨M,hs,hd,o,?_⟩
  rw [estimate,weight_append,weight_append]
  omega
#print axioms tree_match

theorem anchor (vs : T.valid s) (ns : s≠T.root) (xs ys : List Nat) (c : Nat) (lo : 0<i) :
    balanceAt (level T s) xs (List.replicate c (T.par s)++ys) i =
      balanceAt (level T s) xs ys i - c := by
  have w : level T s (T.par s)=1 :=
    (center_level vs (i:=1) (by have := T.depth_step _ vs ns; omega)).1
  have cnt : (List.replicate c (T.par s)).countP (past (level T s) i)=c := by
    rw [List.countP_eq_length.mpr _,List.length_replicate]
    intro x hx
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    exact decide_eq_true (by rw [w]; exact lo)
  rw [balanceAt,balanceAt,List.countP_append,cnt]
  omega
#print axioms anchor

end Scan
end P2775Temporal
