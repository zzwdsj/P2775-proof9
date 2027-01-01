import TwoLenders
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable {R U K I F : List Wire} {D : Holes}

def SameFront (T : RootedTree) (s : Nat) (A B : Holes) :=
  ∀ x, 0<level T s x → A x=B x

inductive Donate (T : RootedTree) (s : Nat) (A : Holes) : Bool → Holes → Nat → Prop where
  | none : Donate T s A false A 0
  | give {v} : A (T.par s)=false → A v=true → 0<level T s v →
      Donate T s A true (shift A (v,T.par s)) (T.cutTree.distance v (T.par s))

theorem Donation.defer (vs : T.valid s) (ns : s≠T.root) (g : Donation T s (T.par s) A D k) :
    Donate T s A (!(A (T.par s))) D k := by
  cases g with
  | free h => rw [h]; exact .none
  | take b f i => rw [b]; exact .give b f ((front_level vs ns).mpr i)

theorem Donate.real (vs : T.valid s) (ns : s≠T.root)
    (g : Donate T s A (!(A (T.par s))) D k) : Donation T s (T.par s) A D k := by
  generalize e : (!(A (T.par s)))=b at g
  cases g with
  | none => exact .free (by simpa using e)
  | give b f i => exact .take b f ((front_level vs ns).mp i)

theorem RearBoard.front {l H} (g : RearBoard T s A l y H)
    (vs : T.valid s) (ns : s≠T.root) (down : Descent T s l y) : SameFront T s H A := by
  obtain ⟨a,r,eq,e,b⟩ := g.chosen
  rw [eq] at down
  have ca : Child T.par T.root s a := by cases down <;> assumption
  intro x hx
  exact (b.outside x (Bool.eq_false_iff.mpr (mt limb_true.mp (forward_outside vs ns e.2.1 ca hx)))).symm

theorem ProbeBoard.front {H} (g : ProbeBoard T s (T.par s) y A D H k)
    (ns : s≠T.root) : SameFront T s H D := by
  intro x hx
  exact (g.balanced.outside x (by simp [back,limb_true.mpr ((front_level g.edge.1 ns).mp hx)])).symm

theorem BalancedOn.switch {R : Region} {H : Holes} (b : BalancedOn T D H R)
    (vd : ValidHoles T.cutTree D) (vh : ValidHoles T.cutTree H)
    (vb : ValidHoles T.cutTree B) (same : ∀ x, R x=true → D x=B x) :
    ∃ J, ValidHoles T.cutTree J ∧ BalancedOn T B J R ∧
      (∀ x, R x=true → H x=J x) ∧ totalBill T B J≤totalBill T D H := by
  let J : Holes := fun x => if R x then H x else B x
  have vj : ValidHoles T.cutTree J := by
    intro x m
    unfold J at m
    split at m
    · exact vh _ m
    · exact vb _ m
  have keep : ∀ x, R x=true → H x=J x := by intro x h; simp [J,h]
  have ext : ∀ x, R x=false → B x=J x := by intro x h; simp [J,h]
  obtain ⟨p,dp,price,_⟩ := b.attain vd vh
  have dj : Delta B J p := by
    refine ⟨dp.well,?_,?_⟩
    · intro x
      rw [dp.sources]
      cases e : R x with
      | true => rw [same _ e,keep _ e]
      | false => rw [b.outside _ e,ext _ e]; simp
    · intro x
      rw [dp.targets]
      cases e : R x with
      | true => rw [same _ e,keep _ e]
      | false => rw [b.outside _ e,ext _ e]; simp
  exact ⟨J,vj,⟨by rw [← volume_congr same,← volume_congr keep,b.balance],ext⟩,
    keep,by rw [← price]; exact dj.tree_bill vb vj⟩

theorem ProbeBoard.switch {H j} (g : ProbeBoard T s (T.par s) y A D H k)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (don : Donation T s (T.par s) A B j) :
    ∃ J, ProbeBoard T s (T.par s) y A B J j ∧
      (∀ x, back T s (T.par s) x=true → H x=J x) ∧ totalBill T B J≤totalBill T D H := by
  obtain ⟨_,vb,bw⟩ := don.real g.edge va ha
  obtain ⟨J,vj,bal,keep,le⟩ := g.balanced.switch (g.donation.real g.edge va ha).2.1 g.valid vb
    fun x hx => (g.donation.rear g.edge x hx).symm.trans (don.rear g.edge x hx)
  have bs : back T s (T.par s) s=true := by
    simp [back,Bool.eq_false_iff.mpr (mt limb_true.mp (center_not_branch _ _ _))]
  have by' : back T s (T.par s) y=true := by
    simp [back,Bool.eq_false_iff.mpr (mt limb_true.mp g.outside)]
  have fw : back T s (T.par s) (T.par s)=false := by
    simp [back,limb_true.mpr (branch_self g.edge.2.2)]
  exact ⟨J,⟨g.edge,g.rear,g.outside,⟨(bal.outside _ fw).symm.trans bw,
    (keep _ bs).symm.trans g.clear.2.1,(keep _ by').symm.trans g.clear.2.2⟩,vj,don,bal⟩,keep,le⟩

-- CHECKPOINT Donate.give 扣一个真实前方原空点并加 w，ProbeBoard.switch 允许前方独立选捐出者，用原 Delta 证明后方准备费不增。
#print axioms Donation.defer
#print axioms ProbeBoard.switch
end P2775Temporal
