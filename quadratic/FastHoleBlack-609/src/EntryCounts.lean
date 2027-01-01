import EntryFlow
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}

def limb (T : RootedTree) (s a : Nat) := edgeSide T.cutTree.cuts a s

theorem limb_true {a x} : limb T s a x=true ↔ Inside T s a x :=
  edgeSide_true _ _ _ _

theorem RearPrep.conserve {d H} (h : RearPrep T s A d y H p)
    (va : ValidHoles T.cutTree A) {a} (e : T.cutTree.edge s a) :
    volume T A (limb T s a) = volume T H (limb T s a) := by
  apply h.delta.balance va h.valid
  intro z hz
  rw [limb_true,limb_true]
  exact branch_iff_of_avoid e (h.localPairs z hz)

theorem Delta.unchanged (h : Delta A B p) {x}
    (out : ∀ e∈p, e.1≠x ∧ e.2≠x) : A x=B x := by
  have ns : x∉src p := by
    intro hx
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hx
    exact (out e he).1 eq
  have nd : x∉dst p := by
    intro hx
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hx
    exact (out e he).2 eq
  rw [h.sources] at ns
  rw [h.targets] at nd
  cases a : A x <;> cases b : B x <;> simp_all

theorem RearPrep.unchanged {d H} (h : RearPrep T s A d y H p) :
    ∃ a l, d=a::l ∧ T.cutTree.edge s a ∧ ∀ x, ¬Inside T s a x → A x=H x := by
  obtain ⟨a,l,eq,e,inside⟩ := h.chosen
  refine ⟨a,l,eq,e,?_⟩
  intro x out
  exact h.delta.unchanged fun z hz =>
    ⟨fun g => out (g ▸ (inside z hz).1),fun g => out (g ▸ (inside z hz).2)⟩

theorem volume_congr {R : Region} (eq : ∀ x, R x=true → A x=B x) :
    volume T A R = volume T B R := by
  apply List.countP_congr
  intro x _
  cases h : R x with
  | false => simp
  | true => simp [eq x h]

def back (T : RootedTree) (s w : Nat) : Region :=
  fun x => !limb T s w x

theorem Donation.rear {D k} (d : Donation T s w A D k) (edge : T.cutTree.edge s w) :
    ∀ x, back T s w x=true → A x=D x := by
  intro x hx
  have out : ¬Inside T s w x := by
    intro i
    simp [back,limb_true.mpr i] at hx
  cases d with
  | free => rfl
  | @take v b f i =>
    have nx : x≠v := fun e => out (e.symm ▸ i)
    have nw : x≠w := by
      intro e
      subst x
      exact out (branch_self edge.2.2)
    simp [shift,nx,nw]

theorem ProbePrep.conserve {H k} (h : ProbePrep T s w y A H k p)
    (va : ValidHoles T.cutTree A) (ha : A s=true) :
    volume T A (back T s w) = volume T H (back T s w) := by
  obtain ⟨D,d,delta,out⟩ := h.prepare
  rw [volume_congr (T:=T) (d.rear h.edge)]
  apply delta.balance (d.real h.edge va ha).2.1 h.valid
  intro e he
  have a := mt limb_true.mp (out e he).1
  have b := mt limb_true.mp (out e he).2
  simp [back,Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr b]


def minusRegion (R C : Region) : Region := fun x => R x && !C x

theorem volume_partition (A : Holes) (R C : Region) :
    volume T A R = volume T A (fun x => R x && C x) + volume T A (minusRegion R C) := by
  unfold volume minusRegion
  dsimp only
  induction T.vertices with
  | nil => simp
  | cons x l ih =>
    cases a : A x <;> cases b : R x <;> cases c : C x <;>
      simp only [List.countP_cons,a,b,c] <;> simp <;> omega


theorem volume_sub (A : Holes) (R C : Region)
    (sub : ∀ x, C x=true → R x=true) :
    volume T A R = volume T A C + volume T A (minusRegion R C) := by
  have eq : (fun x => R x && C x) = C := by
    funext x
    cases h : C x <;> simp [h]
    exact sub x h
  simpa only [eq] using volume_partition (T:=T) A R C

theorem volume_cap (T : RootedTree) (B : Holes) (R : Region) :
    volume T B R ≤ T.vertices.countP R := by
  unfold volume
  induction T.vertices with
  | nil => simp
  | cons x l ih =>
    cases a : B x <;> cases b : R x <;> simp [List.countP_cons,a,b] <;> omega

theorem child_counts {H} (h : RearPrep T s A [y] y H p)
    (va : ValidHoles T.cutTree A) :
    let Y := limb T s y
    1 ≤ volume T H Y ∧ volume T H Y ≤ T.vertices.countP Y ∧
    volume T H Y = volume T A Y ∧ ∀ x, Y x=false → A x=H x := by
  obtain ⟨a,l,eq,e,out⟩ := h.unchanged
  cases eq
  exact ⟨List.countP_pos_iff.mpr ⟨y,e.2.1,(Bool.and_eq_true _ _).mpr
    ⟨h.clear y (by simp),limb_true.mpr (branch_self e.2.2)⟩⟩,
    volume_cap _ _ _,(h.conserve va e).symm,
    fun x hx => out x (fun i => by rw [limb_true.mpr i] at hx; contradiction)⟩


def blockedCount (T : RootedTree) (A : Holes) (C : Region) :=
  volume T (fun x => !A x) C

theorem center_fill {C : Region} (clear : ∀ x, C x=true → B x=true) :
    volume T B C = volume T A C + blockedCount T A C := by
  unfold blockedCount volume
  dsimp only
  induction T.vertices with
  | nil => simp
  | cons x l ih =>
    cases c : C x with
    | false => simp [List.countP_cons,c,ih]
    | true =>
      cases a : A x <;> simp [List.countP_cons,a,c,clear x c] <;> omega

theorem group_balance {R C Y : Region}
    (total : volume T A R = volume T B R)
    (centers : ∀ x, C x=true → R x=true)
    (clear : ∀ x, C x=true → B x=true)
    (sub : ∀ x, Y x=true → minusRegion R C x=true) :
    let G := minusRegion (minusRegion R C) Y
    volume T B Y + volume T B G + blockedCount T A C =
      volume T A Y + volume T A G := by
  dsimp only
  rw [volume_sub A R C centers,volume_sub B R C centers,
    volume_sub A _ Y sub,volume_sub B _ Y sub,center_fill (A:=A) clear] at total
  omega

def peer0 (T : RootedTree) (s w y : Nat) :=
  minusRegion (minusRegion (back T s w) (· == s)) (limb T s y)

theorem probe_counts {H k} (h : ProbePrep T s w y A H k p)
    (va : ValidHoles T.cutTree A) (ha : A s=true) :
    let Y := limb T s y
    let G := peer0 T s w y
    1 ≤ volume T H Y ∧ volume T H Y ≤ T.vertices.countP Y ∧
    volume T H G ≤ T.vertices.countP G ∧
    volume T H Y + volume T H G = volume T A Y + volume T A G := by
  have sub : ∀ x, limb T s y x=true → minusRegion (back T s w) (· == s) x=true := by
    intro x hx
    have i := limb_true.mp hx
    have ns : x≠s := by intro eq; subst x; exact center_not_branch _ _ _ i
    have ne : y≠w := by
      intro eq
      exact h.outside (eq.symm ▸ branch_self h.edge.2.2)
    have no := branch_disjoint T.cutTree.compatible h.rear.2.2 h.edge.2.2
      (sep_valid (T:=T.cutTree) h.rear.2.1 h.edge.2.1 ne) x i
    have f : limb T s w x=false := Bool.eq_false_iff.mpr (mt limb_true.mp no)
    simp [minusRegion,back,f,ns]
  have c : ∀ x, (x == s)=true → back T s w x=true := by
    intro x hx
    have e := beq_iff_eq.mp hx
    subst x
    have f : limb T s w s=false :=
      Bool.eq_false_iff.mpr (mt limb_true.mp (center_not_branch _ _ _))
    simp [back,f]
  have eq := group_balance (h.conserve va ha) c
    (fun x hx => (beq_iff_eq.mp hx).symm ▸ h.clear.2.1) sub
  have z : blockedCount T A (· == s) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x _
    by_cases e : x=s <;> simp [e,ha]
  simp only [z,Nat.add_zero] at eq
  exact ⟨List.countP_pos_iff.mpr ⟨y,h.rear.2.1,(Bool.and_eq_true _ _).mpr
    ⟨h.clear.2.2,limb_true.mpr (branch_self h.rear.2.2)⟩⟩,
    volume_cap _ _ _,volume_cap _ _ _,eq⟩


#print axioms child_counts
#print axioms probe_counts
#print axioms group_balance
end P2775Temporal
