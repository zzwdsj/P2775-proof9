import FrontRefund
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s v z x j a l c p : Nat} {A B : Holes} {Q : List ParkEntry}

variable {need : Bool} {D : Holes} {d : Nat}

inductive RealDebit (T : RootedTree) (s : Nat) (A : Holes) : Bool → Holes → Nat → Prop where
  | none : RealDebit T s A false A 0
  | give {v} : A (T.par s)=false → A v=true → 0<level T s v →
      FirstReal T s A v →
      RealDebit T s A true (seeded A (T.par s) v) (level T s v-1+radial T s v)

theorem RealDebit.donate (vs : T.valid s) (g : RealDebit T s A need D d) :
    Donate T s A need D d := by
  cases g with
  | none => exact .none
  | give hw hv pv _ => rw [← donor_distance vs pv]; exact .give hw hv pv
#print axioms RealDebit.donate
theorem Donate.first (vs : T.valid s) (va : ValidHoles T.cutTree A)
    (g : Donate T s A need D d) (f : FrontCost T s Q D a l c p) :
    ∃ E e q, RealDebit T s A need E e ∧ FrontCost T s Q E a l c q ∧ e+q≤d+p := by
  cases g with
  | none => exact ⟨_,_,_,.none,f,Nat.le_refl _⟩
  | give hw hv pv =>
    obtain ⟨z,q,hz,pos,fr,fc,le⟩ := normalize_give vs va hw hv pv f
    exact ⟨_,_,_,.give hw hz pos fr,fc,by rw [← donor_distance vs pos]; exact le⟩
#print axioms Donate.first
theorem RealDebit.temporary (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (g : RealDebit T s A true D d) :
    ValidHoles T.cutTree D ∧ A (T.par s)=false ∧ D (T.par s)=true ∧
    ∃ v, A v=true ∧ 0<level T s v ∧ FirstReal T s A v ∧ v≠T.par s ∧
      D v=false ∧ (∀ x, x≠v → x≠T.par s → D x=A x) ∧
      ∀ y, A y=true → D y=false → y=v := by
  cases g with
  | @give v hw hv pv fr =>
    have ne : v≠T.par s := by intro h; rw [h,hw] at hv; contradiction
    have vw : T.cutTree.valid (T.par s) :=
      (ascent_spine vs).valid 1 (by have := T.depth_step _ vs ns; omega)
    refine ⟨?_,hw,by simp [seeded,shift,Ne.symm ne],v,hv,pv,fr,ne,by simp [seeded,shift],
      fun x h k => by simp [seeded,shift,h,k],?_⟩
    · intro x h
      simp only [seeded,shift] at h
      split at h
      · contradiction
      · split at h
        · subst x; exact vw
        · exact va _ h
    · intro y hy h
      by_cases e : y=v
      · exact e
      · simp [seeded,shift,e,hy] at h
#print axioms RealDebit.temporary
def RealBudget (T : RootedTree) (W : World) (n : Nat) :=
  ∃ t p E e Q F u k i,
    ArithmeticOffer T W.robot W.holes t p ∧ RealDebit T W.robot W.holes t.need E e ∧
    Good T W.robot Q ∧ t.b≤0 ∧ FrontPlan T W.robot Q E F u k i ∧
    Selected T W.robot Q E F i ∧ u.length=t.a ∧ k.length=t.l ∧ i.length=t.b.natAbs ∧
    p+(e+2*Q.length+frontPrice T W.robot F u k i)+T.dep W.robot≤n

variable {W : World} {n : Nat}

theorem ArithmeticBudget.select (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (g : ArithmeticBudget T W n) :
    RealBudget T W n := by
  obtain ⟨t,p,_,offer,⟨D,d,Q,f,don,good,neg,fc,rfl⟩,bill⟩ := g
  obtain ⟨E,e,q,debit,⟨F,u,k,i,plan,au,lk,ic,rfl⟩,le⟩ := don.first vs va fc
  have valid : ValidHoles T.cutTree E := by
    cases h : t.need with
    | false => rw [h] at debit; cases debit; exact va
    | true => rw [h] at debit; exact (debit.temporary vs ns va).1
  obtain ⟨G,U,K,pg,sel,ru,rk,price⟩ := plan.select_all valid
  obtain ⟨p',of',refund⟩ := offer.refund (a:=U.length) (l:=K.length) (by omega) (by omega)
  refine ⟨_,_,_,_,_,_,_,_,_,of',debit,good,neg,pg,sel,rfl,rfl,ic,?_⟩
  unfold loadFee at price
  omega
#print axioms ArithmeticBudget.select
theorem real_budget_iff (vs : T.valid W.robot)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    SolvesWithin T W n ↔ W.robot=T.root ∨ (W.robot≠T.root ∧ RealBudget T W n) := by
  rw [arithmetic_budget_iff vs va ha]
  refine or_congr_right (and_congr_right fun ns => ⟨ArithmeticBudget.select vs ns va,?_⟩)
  rintro ⟨t,p,E,e,Q,F,u,k,i,o,d,g,neg,plan,_,au,lk,ic,bill⟩
  exact ⟨t,p,_,o,⟨E,e,Q,_,d.donate vs,g,neg,⟨F,u,k,i,plan,au,lk,ic,rfl⟩,rfl⟩,bill⟩
#print axioms real_budget_iff
end P2775Temporal
