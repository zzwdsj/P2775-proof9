import MainLine
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable (I : InputTree) {x y o : Nat} {l : List Nat} {W V : World}

def InputTree.link (u v : Nat) := u<I.n ∧ v∈I.g u
def InputTree.moves := Trace (fun _ _ => 1) (fun _ => I.link) I.link

theorem InputTree.link_iff : I.link x y ↔ I.tree.cutTree.edge x y := by
  rw [rooted_edge_eq]
  exact ⟨fun a => (I.edges a.1).mp a.2,fun a =>
    ⟨I.valid_iff.mp a.1,(I.edges (I.valid_iff.mp a.1)).mpr a⟩⟩
#print axioms InputTree.link_iff

theorem InputTree.moves_iff :
    I.moves o l W V ↔ Primitive I.tree.cutTree o l W V := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | exchange a b c d e f _ ih =>
      have edge := I.link_iff.mp f
      have q := Trace.exchange a b c d e edge ih
      rw [show I.tree.cutTree.distance _ _=1 from edge.2.2] at q
      exact q
    | robot a b c _ ih => exact .robot (I.link_iff.mp a) b c ih
  intro h
  induction h with
  | nil => exact .nil _
  | exchange a b c d e f _ ih =>
    rw [show I.tree.cutTree.distance _ _=1 from f.2.2]
    exact .exchange a b c d e (I.link_iff.mpr f) ih
  | robot a b c _ ih => exact .robot (I.link_iff.mpr a) b c ih
#print axioms InputTree.moves_iff

def InputTree.within (W : World) (B : Nat) :=
  W.holes W.robot=true ∧ ∃ V o l, V.robot=I.t ∧ I.moves o l W V ∧ o+l.length≤B

theorem InputTree.within_iff (free : W.holes W.robot=true) (B : Nat) :
    I.within W B ↔ SolvesWithin I.tree W B := by
  simp only [InputTree.within,free,true_and,InputTree.moves_iff,SolvesWithin]
  rfl
#print axioms InputTree.within_iff

theorem InputTree.walk_depth {z : Nat} (w : P2775Trace.Walk I.link x l z) :
    I.tree.dep x≤l.length+I.tree.dep z := by
  induction w with
  | nil => simp
  | @cons u v l z a _ ih =>
    have edge := (I.edges a.1).mp a.2
    rw [List.length_cons]
    rcases edge.2.2 with ⟨ne,rfl⟩|⟨ne,rfl⟩
    · rw [I.tree.depth_step _ edge.1 ne]; omega
    have := I.tree.depth_step _ edge.2.1 ne
    omega
#print axioms InputTree.walk_depth

theorem InputTree.walk_free {z : Nat} {A : Holes}
    (w : P2775Trace.Walk (fun a b => b∈I.g a) x l z) (hx : x<I.n)
    (ok : ∀ a∈x::l, A a=true) :
    I.moves 0 l ⟨x,A⟩ ⟨z,A⟩ := by
  induction w with
  | nil => exact .nil _
  | @cons u v l z a _ ih =>
    exact .robot ⟨hx,a⟩ (ok _ (.head _)) (ok _ (.tail _ (.head _)))
      (ih (I.edge _ hx _ a).1 (fun _ m => ok _ (.tail _ m)))
#print axioms InputTree.walk_free

theorem InputTree.free_cost (h : W.robot<I.n)
    (ok : (W.robot::I.route W.robot).all W.holes=true) (B : Nat) :
    I.within W B ↔ (I.route W.robot).length≤B := by
  have all := List.all_eq_true.mp ok
  constructor
  · rintro ⟨_,V,o,m,e,r,le⟩
    have a := I.walk_depth (trace_walk r)
    rw [e,show I.t=I.tree.root from rfl,I.tree.root_depth] at a
    change (I.route W.robot).length≤_ at a
    omega
  exact fun le => ⟨all _ (.head _),_,0,_,rfl,
    I.walk_free (I.simple h).1 h all,by simpa using le⟩
#print axioms InputTree.free_cost
end Scan
end P2775Temporal
