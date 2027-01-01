import CountReal
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {need : Bool} {d : List Nat} {m g : Nat}

theorem shallow_free (T : RootedTree) (s y m g : Nat) (A : Holes) :
    shallowHoles T A s y m g s=true := by
  have bs : back T s (T.par s) s=true := by
    simp [back,Bool.eq_false_iff.mpr (mt limb_true.mp (center_not_branch _ _ _))]
  simp [shallowHoles,joint,bs]

theorem CountEntry.axis (e : CountEntry T s A need d y h H n)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    Axis T y s h ∧ ValidHoles T.cutTree H ∧ (h=0 ∨ RearSpan T y s h H) := by
  cases e with
  | direct => exact ⟨⟨vs,Nat.zero_le _,rfl,ns⟩,va,.inl rfl⟩
  | @child y vy _ cy _ =>
    have sp := child_span vy cy (shallow_free T s y (volume T A (limb T s y))
      (volume T A (siblings T s y)) A)
    exact ⟨sp.axis ns,(shallow_layout vs ns vy cy).joint_valid va (volume_cap _ _ _)
      (volume_cap _ _ _),.inr sp⟩
  | @probe y m g vy _ _ cy _ cm cg _ =>
    have sp := child_span vy cy (shallow_free T s y m g A)
    exact ⟨sp.axis ns,(shallow_layout vs ns vy cy).joint_valid va cm cg,.inr sp⟩
  | @deep l u y a r m g deep _ cy walk head _ cm cg _ =>
    have v := Walk.valid_vertices walk vs
    have layout := deep.layout v head cy
    have vy := v y (by simp)
    have vj := layout.joint_valid va cm cg
    have step := T.depth_step y vy cy.1
    rw [cy.2] at step
    have dep := (deep.depths (by
      intro z hz
      apply v
      simp at hz ⊢
      exact hz.imp_right (fun f => f.imp_right Or.inl))).1
    obtain ⟨eq,mem,nar⟩ := deep.climb (y:=y) (j:=1) cy.2
    rw [show l.length+2=1+l.length+1 by omega]
    refine ⟨⟨vy,by omega,eq,ns⟩,vj,.inr ⟨vy,by omega,by omega,eq,?_,nar⟩⟩
    intro i lo hi
    rcases List.mem_cons.mp (mem i lo hi) with atS|inside
    · have out : limb T s a s=false :=
        Bool.eq_false_iff.mpr (mt limb_true.mp (center_not_branch _ _ _))
      simp [atS,joint,out,ha]
    · have c : chainRegion l u (ascent T y i)=true := List.contains_iff_mem.mpr inside
      simp [joint,(layout.centers _ c).2,c]

theorem Axis.is_back (ax : Axis T y s h) (low : level T y x≤h) :
    back T s (T.par s) x=true := by
  have out : ¬Inside T s (T.par s) x := by
    rw [← front_level ax.vs ax.ne,ax.proj]
    omega
  simp [back,Bool.eq_false_iff.mpr (mt limb_true.mp out)]

theorem RearSpan.copy (sp : RearSpan T y s h H) (ns : s≠T.root)
    (same : ∀ z, back T s (T.par s) z=true → H z=J z) : RearSpan T y s h J := by
  refine ⟨sp.start,sp.positive,sp.limit,sp.top,?_,sp.narrow⟩
  intro i lo hi
  rw [← same _ ((sp.axis ns).is_back (by
    have e : level T y (ascent T y i)=i := spine_project (ascent_spine sp.start) (Nat.le_trans hi sp.limit)
    omega))]
  exact sp.free _ lo hi

theorem Donation.shallow {k} (don : Donation T s (T.par s) A D k)
    (edge : T.cutTree.edge s (T.par s)) (ns : s≠T.root) (vy : T.valid y)
    (cy : Child T.par T.root s y) (m g : Nat) :
    (∀ x, back T s (T.par s) x=true → shallowHoles T A s y m g x=shallowHoles T D s y m g x) ∧
    adjustPrice T A s y m g=adjustPrice T D s y m g ∧
    volume T A (limb T s y)=volume T D (limb T s y) ∧
    volume T A (siblings T s y)=volume T D (siblings T s y) := by
  have ey : ∀ z, limb T s y z=true → A z=D z := fun z hz =>
    don.rear edge z (below_back edge.1 ns vy cy hz).1
  have eg : ∀ z, siblings T s y z=true → A z=D z := by
    intro z hz
    simp only [siblings,peer0,minusRegion,Bool.and_eq_true] at hz
    exact don.rear edge z hz.1.1
  have ei : ∀ z, interior T s y z=true → A z=D z :=
    fun z hz => ey z ((Bool.and_eq_true _ _).mp hz).1
  refine ⟨?_,?_,volume_congr ey,volume_congr eg⟩
  · intro x hx
    simp only [shallowHoles,joint,hx,if_true,choice_congr ei,choice_congr eg]
  · rw [adjustPrice,adjustPrice,choice_congr ei,choice_congr eg]

#print axioms CountEntry.axis
#print axioms RearSpan.copy
#print axioms Donation.shallow

end P2775Temporal
