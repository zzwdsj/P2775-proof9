import StationDepth
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

theorem Descent.up {l} (down : Descent T s l y) : ascent T y l.length=s := by
  induction down with
  | last c => exact c.2
  | more c _ ih => rw [List.length_cons,ascent,ih,c.2]

theorem Descent.first_up {l} (down : Descent T s (a::l) y) : ascent T y l.length=a := by
  cases down with
  | last => rfl
  | more _ t => exact Descent.up t

theorem Axis.first_axis (ax : Axis T y s h) (pos : 0<h) :
    Axis T y (ascent T y 1) 1 := by
  have lt := ax.strict
  have dep := (ascent_level ax.vy (i:=1) (by omega)).2
  exact ⟨ax.vy,by omega,rfl,fun e => by rw [e,T.root_depth] at dep; omega⟩

theorem SideAt.off (side : SideAt T y i x) : x≠ascent T y i := by
  obtain ⟨z,_,ins⟩ := side
  rintro rfl
  exact center_not_branch _ _ _ ins

theorem CountEntry.inventory (e : CountEntry T s A need d y h H n)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (pos : 0<h) :
    (∃ m g, ChosenGroups T A H (ascent T y 1) y m g) ∧
    (∀ x, 1<h → SideAt T y h x → H x=A x) := by
  have ax := (e.axis vs ns va ha).1
  cases e with
  | direct => omega
  | child vy _ cy pm =>
    rw [show ascent T _ 1=s from cy.2]
    exact ⟨⟨_,_,(shallow_layout vs ns vy cy).chosen A pm (volume_cap _ _ _) (volume_cap _ _ _)⟩,
      fun _ lt => False.elim (by omega)⟩
  | probe vy _ _ cy pm cm cg _ =>
    rw [show ascent T _ 1=s from cy.2]
    exact ⟨⟨_,_,(shallow_layout vs ns vy cy).chosen A pm cm cg⟩,fun _ lt => False.elim (by omega)⟩
  | @deep l u y a r m g deep _ cy walk head pm cm cg _ =>
    rw [show ascent T y 1=u from cy.2]
    refine ⟨⟨m,g,(deep.layout (Walk.valid_vertices walk vs) head cy).chosen A pm cm cg⟩,?_⟩
    intro x _ side
    have down : Descent T s (l++[u,y]) y := by simpa using deep.down (.last cy)
    rw [head] at down
    have len : l.length+2=r.length+1 := by simpa using congrArg List.length head
    have prev : ascent T y (l.length+2-1)=a := by rw [len,Nat.add_sub_cancel]; exact Descent.first_up down
    have inRight : Inside T a s x := by
      rw [← prev,← ax.top]
      exact (projection_branch (ascent_spine ax.vy) pos ax.bound x).mp
        (Nat.le_of_eq (side.level_eq ax.vy).symm)
    have edge : T.cutTree.edge a s := by
      rw [← prev,← ax.top]
      exact spine_edge (ascent_spine ax.vy) (i:=l.length+1) ax.bound
    have outside := (opposite_branch edge.2.2 x).mpr inRight
    simp [joint,Bool.eq_false_iff.mpr (mt limb_true.mp outside)]

#print axioms Descent.up
#print axioms Descent.first_up
#print axioms Axis.first_axis
#print axioms SideAt.off
#print axioms CountEntry.inventory

end P2775Temporal
