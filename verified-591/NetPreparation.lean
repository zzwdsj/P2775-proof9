import CutOptimal
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

theorem pair_equal_lists {l r : List Nat} (eq : l.length=r.length) :
    ∃ p : PairList Nat, src p=l ∧ dst p=r := by
  induction l generalizing r with
  | nil =>
    have := List.length_eq_zero_iff.mp eq.symm
    subst r
    exact ⟨[],rfl,rfl⟩
  | cons a l ih =>
    cases r with
    | nil => simp at eq
    | cons b r =>
      obtain ⟨p,h,k⟩ := ih (by simpa using eq)
      exact ⟨(a,b)::p,congrArg (a::·) h,congrArg (b::·) k⟩

structure BalancedOn (T : RootedTree) (A B : Holes) (R : Region) : Prop where
  balance : volume T A R = volume T B R
  outside : ∀ z, R z=false → A z=B z

theorem BalancedOn.attain {R : Region} (h : BalancedOn T A B R)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B) :
    ∃ p, Delta A B p ∧ cost T.cutTree.distance p=totalBill T A B ∧
      ∀ e∈p, R e.1=true ∧ R e.2=true := by
  let l := T.vertices.filter (fun z => A z && !B z)
  let r := T.vertices.filter (fun z => B z && !A z)
  have nl : l.Nodup := List.filter_sublist.nodup T.nd
  have nr : r.Nodup := List.filter_sublist.nodup T.nd
  have ml : ∀ z, z∈l ↔ A z=true ∧ B z=false := by
    intro z
    simp only [l,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true']
    exact ⟨fun g => g.2,fun g => ⟨va z g.1,g⟩⟩
  have mr : ∀ z, z∈r ↔ B z=true ∧ A z=false := by
    intro z
    simp only [r,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true']
    exact ⟨fun g => g.2,fun g => ⟨vb z g.1,g⟩⟩
  have all : volume T A (fun _ => true) = volume T B (fun _ => true) := by
    rw [volume_sub A _ R (fun _ _ => rfl),volume_sub B _ R (fun _ _ => rfl),h.balance]
    exact congrArg (_ + ·) (volume_congr (fun z hz => h.outside z (by simpa [minusRegion] using hz)))
  have left := volume_split va nl ml (fun _ => true)
  have right := volume_split vb nr mr (fun _ => true)
  rw [show (fun x => B x && A x) = (fun x => A x && B x) from
    funext fun _ => Bool.and_comm _ _] at right
  have len : l.length=r.length := by
    rw [left,right] at all
    simpa using all
  obtain ⟨p,hs,hd⟩ := pair_equal_lists len
  have hp : Delta A B p := by
    constructor
    · rw [← hs] at nl ml
      rw [← hd] at nr mr
      exact ⟨nl,nr,fun z hz g => Bool.noConfusion
        (((ml z).mp hz).1.symm.trans ((mr z).mp g).2)⟩
    · rwa [hs]
    · rw [hd]
      exact fun z => (mr z).trans and_comm
  obtain ⟨q,hq,fee⟩ := hp.minimize va vb
  refine ⟨q,hq,fee,?_⟩
  intro e he
  obtain ⟨⟨i,j⟩,⟨k,g⟩⟩ := hq.ends he
  constructor
  · cases z : R e.1
    · rw [h.outside _ z,j] at i; contradiction
    · rfl
  · cases z : R e.2
    · rw [h.outside _ z,g] at k; contradiction
    · rfl

#print axioms BalancedOn.attain

structure RearBoard (T : RootedTree) (s : Nat) (A : Holes) (d : List Nat)
    (y : Nat) (H : Holes) : Prop where
  walk : Walk T.cutTree.edge s d y
  clear : ∀ z∈s::d, H z=true
  valid : ValidHoles T.cutTree H
  chosen : ∃ a l, d=a::l ∧ T.cutTree.edge s a ∧ BalancedOn T A H (limb T s a)

theorem RearPrep.board {d H} (h : RearPrep T s A d y H p) (va : ValidHoles T.cutTree A) :
    RearBoard T s A d y H := by
  obtain ⟨a,l,eq,e,out⟩ := h.unchanged
  exact ⟨h.walk,h.clear,h.valid,a,l,eq,e,h.conserve va e,fun z hz =>
    out z (fun i => by rw [limb_true.mpr i] at hz; contradiction)⟩

theorem RearBoard.attain {d H} (h : RearBoard T s A d y H) (va : ValidHoles T.cutTree A) :
    ∃ p, RearPrep T s A d y H p ∧ cost T.cutTree.distance p=totalBill T A H := by
  obtain ⟨a,l,eq,e,bal⟩ := h.chosen
  obtain ⟨p,del,fee,inside⟩ := bal.attain va h.valid
  have localize : ∀ z∈p, Inside T s a z.1 ∧ Inside T s a z.2 :=
    fun z hz => ⟨limb_true.mp (inside z hz).1,limb_true.mp (inside z hz).2⟩
  exact ⟨p,⟨h.walk,h.clear,h.valid,del,fun z hz => same_branch_avoid_center
    (localize z hz).1 (localize z hz).2,a,l,eq,e,localize⟩,fee⟩

structure ProbeBoard (T : RootedTree) (s w y : Nat) (A D H : Holes) (k : Nat) : Prop where
  edge : T.cutTree.edge s w
  rear : T.cutTree.edge s y
  outside : ¬Inside T s w y
  clear : H w=true ∧ H s=true ∧ H y=true
  valid : ValidHoles T.cutTree H
  donation : Donation T s w A D k
  balanced : BalancedOn T D H (back T s w)

theorem ProbePrep.board {H k} (h : ProbePrep T s w y A H k p)
    (va : ValidHoles T.cutTree A) (ha : A s=true) :
    ∃ D, ProbeBoard T s w y A D H k ∧ totalBill T D H ≤ cost T.cutTree.distance p := by
  obtain ⟨D,don,del,out⟩ := h.prepare
  have vd := (don.real h.edge va ha).2.1
  refine ⟨D,⟨h.edge,h.rear,h.outside,h.clear,h.valid,don,?_,?_⟩,del.tree_bill vd h.valid⟩
  · rw [← volume_congr (don.rear h.edge)]
    exact h.conserve va ha
  · intro z hz
    have i : Inside T s w z := limb_true.mp (by simpa [back] using hz)
    exact del.unchanged fun e he =>
      ⟨fun eq => (out e he).1 (eq.symm ▸ i), fun eq => (out e he).2 (eq.symm ▸ i)⟩

theorem ProbeBoard.attain {D H k} (h : ProbeBoard T s w y A D H k)
    (va : ValidHoles T.cutTree A) (ha : A s=true) :
    ∃ p, ProbePrep T s w y A H k p ∧ cost T.cutTree.distance p=totalBill T D H := by
  obtain ⟨p,del,fee,inside⟩ := h.balanced.attain (h.donation.real h.edge va ha).2.1 h.valid
  have off : ∀ z, back T s w z=true → ¬Inside T s w z := by
    intro z hz i
    simp [back,limb_true.mpr i] at hz
  exact ⟨p,⟨h.edge,h.rear,h.outside,h.clear,h.valid,D,h.donation,del,
    fun e he => ⟨off _ (inside e he).1,off _ (inside e he).2⟩⟩,fee⟩

#print axioms RearBoard.attain
#print axioms ProbeBoard.attain

end P2775Temporal
