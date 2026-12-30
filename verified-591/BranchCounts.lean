import PeerCancel
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

theorem Adj.branch_count (G : Adj T) (A : Holes) (vy : T.valid y) (cy : Child T.par T.root u y) :
    volume T A (limb T u y)=(G.sideDepths A y).length+(A y).toNat := by
  have p := G.rear_perm A vy cy.1
  have e : rearPoints T y A=points T A (limb T u y) := by
    unfold rearPoints points
    apply List.filter_congr
    intro x vx
    exact congrArg (fun b => A x && b)
      (Bool.eq_iff_iff.mpr ((back_anc vy cy.1 vx).trans (in_limb vy cy vx).symm))
  rw [e,Adj.collect] at p
  have len := p.length_eq
  rw [List.length_append,List.length_map] at len
  change (if A y then [0] else []).length+(G.sideDepths A y).length=_ at len
  rw [volume,List.countP_eq_length_filter]
  unfold points at len
  cases b : A y <;> simp [b] at len ⊢ <;> omega
#print axioms Adj.branch_count

theorem volume_pair (T : RootedTree) (A : Holes) (R : Region) :
    T.vertices.countP R=volume T A R+volume T (fun x => !A x) R := by
  have e := (point_partition T A R).length_eq
  simpa [List.countP_eq_length_filter,volume,points] using e.symm
#print axioms volume_pair

theorem Adj.peer_count (G : Adj T) (A : Holes) (vu : T.valid u) (nu : u≠T.root)
    (my : y∈G.kids u) : volume T A (siblings T u y)=(G.peerDepths A u y).length := by
  simpa [volume,List.countP_eq_length_filter,points] using (G.peer_perm A vu nu my).length_eq.symm
#print axioms Adj.peer_count
end Scan
end P2775Temporal
