import DepthFees
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

theorem depth_size {y : Nat} (vy : T.valid y) : T.dep y≤T.vertices.length := by
  have e : T.cutTree.distance y (ascent T y (T.dep y))=T.dep y :=
    by simpa using (ascent_spine vy).geodesic 0 (T.dep y) (by omega) (by omega)
  exact e ▸ dist_size T y (ascent T y (T.dep y))
#print axioms depth_size

theorem initial_size {d : List Nat} {A H : Holes} {need : Bool} {y h p : Nat}
    (e : CountEntry T s A need d y h H p) (cap : h≤T.vertices.length) :
    p≤3*(T.vertices.length*T.vertices.length)+T.vertices.length ∧ d.length≤h+2 := by
  cases e with
  | direct => simp
  | @child y _ _ _ _ =>
    have := adjust_size T A s y (volume T A (limb T s y)) (volume T A (siblings T s y))
    simp only [List.length_cons,List.length_nil]; omega
  | @probe y m g _ _ _ _ _ hm _ _ =>
    have := fork_size T A s y m g hm
    simp only [List.length_cons,List.length_nil]; omega
  | @deep l u y a r m g _ _ _ _ _ _ hm _ _ =>
    have := fork_size T A u y m g hm
    have cb : blockedCount T A (chainRegion l u)≤T.vertices.length :=
      Nat.le_trans (volume_cap _ _ _) (List.countP_le_length)
    have := Nat.mul_le_mul cb (show l.length+1≤T.vertices.length by omega)
    simp only [chainPrice,List.length_append,List.length_cons,List.length_nil]
    omega
#print axioms initial_size

theorem rear_price_size {R : List Wire} {a l : List Supply} {c : List Nat} (T : RootedTree) (s : Nat) :
    rearPrice T s R a l c≤(R.length+a.length+l.length+c.length)*T.vertices.length := by
  have w := weighted_size R (spanFee T) (fun _ => dist_size T _ _)
  have i := weighted_size (a.map Prod.snd) _ (dist_size T s)
  have j := weighted_size (l.map Prod.snd) _ (dist_size T s)
  have k := weighted_size c _ (dist_size T s)
  simp only [List.length_map] at i j
  simp only [rearPrice,travel,depthSum,weight,Nat.add_mul]
  omega
#print axioms rear_price_size
end Scan
end P2775Temporal
