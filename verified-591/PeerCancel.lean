import BranchSignature
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

theorem perm_cancel {b c : List Nat} (l : List Nat) (h : (l++b).Perm (l++c)) : b.Perm c := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih h.cons_inv
#print axioms perm_cancel

theorem Adj.peer_split (G : Adj T) (A : Holes) (vu : T.valid u) (my : y∈G.kids u) :
    (G.sideDepths A u).Perm (G.collect A T.vertices.length y 1 ++ G.peerDepths A u y) := by
  have nd := (G.child_list vu).nd
  have e : (G.kids u).Perm (y::G.peers u y) := by
    apply same_points nd (List.nodup_cons.mpr ⟨by simp [Adj.peers],List.filter_sublist.nodup nd⟩)
    intro z
    by_cases hz : z=y
    · subst z; simp [my]
    simp [Adj.peers,hz]
  exact e.flatMap_right (fun z => G.collect A T.vertices.length z 1)
#print axioms Adj.peer_split

theorem Adj.peer_equal (G : Adj T) (vu : T.valid u) (nu : u≠T.root)
    (my : y∈G.kids u) (mv : v∈G.kids u) (h : A y=A v)
    (inner : ordered (G.sideDepths A y)=ordered (G.sideDepths A v)) :
    ordered (G.peerDepths A u y)=ordered (G.peerDepths A u v) := by
  obtain ⟨vy,cy⟩ := (G.kid vu nu).mp my
  obtain ⟨vv,cv⟩ := (G.kid vu nu).mp mv
  have p : (G.sideDepths A y).Perm (G.sideDepths A v) :=
    (nearest_perm id _).symm.trans ((List.Perm.of_eq inner).trans (nearest_perm id _))
  have whole : (G.collect A T.vertices.length y 1).Perm (G.collect A T.vertices.length v 1) := by
    rw [G.whole A vy cy.1,G.whole A vv cv.1,h]
    exact List.Perm.append (List.Perm.refl _) (p.map _)
  apply ordered_perm
  apply perm_cancel (G.collect A T.vertices.length y 1)
  exact ((G.peer_split A vu my).symm.trans (G.peer_split A vu mv)).trans
    (whole.symm.append (List.Perm.refl _))
#print axioms Adj.peer_equal
end Scan
end P2775Temporal
