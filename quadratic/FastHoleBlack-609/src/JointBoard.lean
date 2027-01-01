import EntryTolls
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j : Nat} {A B : Holes} {p : PairList Nat}

variable {R C : Region} {m g : Nat}

structure Layout (T : RootedTree) (R C : Region) (u y : Nat) : Prop where
  centers : ∀ x, C x=true → T.valid x ∧ R x=true
  tip : T.valid y ∧ limb T u y y=true
  branch : ∀ x, limb T u y x=true → minusRegion R C x=true
  rest : ∀ x, T.valid x → minusRegion (minusRegion R C) (limb T u y) x=siblings T u y x

def joint (T : RootedTree) (A : Holes) (R C : Region) (u y m g : Nat) : Holes :=
  fun z => if R z then
    if C z || z == y then true
    else if limb T u y z then (groupChoice T A (interior T u y) y (m-1)).holes.contains z
    else (groupChoice T A (siblings T u y) u g).holes.contains z
  else A z

theorem interior_volume (vy : T.valid y) (hy : limb T u y y=true) (A : Holes) :
    volume T A (limb T u y) = volume T A (interior T u y) + (A y).toNat := by
  apply volume_one_more vy
  · simp [interior,minusRegion]
  · intro z
    by_cases e : z=y <;> simp [interior,minusRegion,e,hy]

theorem Layout.cap (h : Layout T R C u y) (cap : m≤T.vertices.countP (limb T u y)) :
    m-1≤T.vertices.countP (interior T u y) := by
  have eq := interior_volume h.tip.1 h.tip.2 (fun _ => true)
  simp [volume] at eq
  change T.vertices.countP (limb T u y) = T.vertices.countP (interior T u y) + 1 at eq
  omega


theorem Layout.joint_valid (h : Layout T R C u y) (va : ValidHoles T.cutTree A)
    (cm : m≤T.vertices.countP (limb T u y)) (cg : g≤T.vertices.countP (siblings T u y)) :
    ValidHoles T.cutTree (joint T A R C u y m g) := by
  intro z hz
  unfold joint at hz
  split at hz
  · split at hz
    · rename_i yes
      rcases Bool.or_eq_true _ _ |>.mp yes with c|e
      · exact (h.centers z c).1
      · exact (beq_iff_eq.mp e).symm ▸ h.tip.1
    · split at hz
      · exact (List.mem_filter.mp ((choice_shape T A _ y (h.cap cm)).2.2.1
          (List.contains_iff_mem.mp hz))).1
      · exact (List.mem_filter.mp ((choice_shape T A _ u cg).2.2.1
          (List.contains_iff_mem.mp hz))).1
  · exact va _ hz

theorem choice_points {r : Nat} (cap : m≤T.vertices.countP R)
    (eq : ∀ z, T.valid z → R z=true →
      B z=(groupChoice T A R r m).holes.contains z) :
    (points T B R).Perm (groupChoice T A R r m).holes ∧ volume T B R=m := by
  obtain ⟨nd,len,sub,_⟩ := choice_shape T A R r cap
  have perm : (points T B R).Perm (groupChoice T A R r m).holes := by
    apply same_points (List.filter_sublist.nodup T.nd) nd
    intro z
    simp only [points,List.mem_filter,Bool.and_eq_true]
    constructor
    · rintro ⟨v,b,k⟩
      rw [eq z v k] at b
      exact List.contains_iff_mem.mp b
    · intro a
      obtain ⟨v,k⟩ := List.mem_filter.mp (sub a)
      exact ⟨v,by rw [eq z v k]; exact List.contains_iff_mem.mpr a,k⟩
  exact ⟨perm,by rw [volume,List.countP_eq_length_filter]; exact perm.length_eq.trans len⟩

structure ChosenGroups (T : RootedTree) (A B : Holes) (u y m g : Nat) : Prop where
  cm : m≤T.vertices.countP (limb T u y)
  cg : g≤T.vertices.countP (siblings T u y)
  ci : m-1≤T.vertices.countP (interior T u y)
  inner : (points T B (interior T u y)).Perm (groupChoice T A (interior T u y) y (m-1)).holes
  peer : (points T B (siblings T u y)).Perm (groupChoice T A (siblings T u y) u g).holes
  countY : volume T B (limb T u y)=m
  countG : volume T B (siblings T u y)=g
  tip : B y=true

theorem Layout.chosen (h : Layout T R C u y) (A : Holes) (pos : 1≤m)
    (cm : m≤T.vertices.countP (limb T u y)) (cg : g≤T.vertices.countP (siblings T u y)) :
    ChosenGroups T A (joint T A R C u y m g) u y m g := by
  let B := joint T A R C u y m g
  have a := h.branch y h.tip.2
  simp only [minusRegion,Bool.and_eq_true,Bool.not_eq_true'] at a
  have tip : B y=true := by simp [B,joint,a.1]
  obtain ⟨pi,ni⟩ := choice_points (A:=A) (B:=B) (r:=y) (h.cap cm) (by
    intro z _ hz
    simp only [interior,minusRegion,Bool.and_eq_true,Bool.not_eq_true'] at hz
    have b := h.branch z hz.1
    simp only [minusRegion,Bool.and_eq_true,Bool.not_eq_true'] at b
    simp [B,joint,b.1,b.2,hz.1,hz.2])
  obtain ⟨pg,ng⟩ := choice_points (A:=A) (B:=B) (r:=u) cg (by
    intro z vz hz
    rw [← h.rest z vz] at hz
    simp only [minusRegion,Bool.and_eq_true,Bool.not_eq_true'] at hz
    have ne : z≠y := by
      intro e
      subst z
      exact Bool.noConfusion (hz.2.symm.trans h.tip.2)
    simp [B,joint,hz.1.1,hz.1.2,hz.2,ne])
  refine ⟨cm,cg,h.cap cm,pi,pg,?_,ng,tip⟩
  change volume T B _ = _
  rw [interior_volume h.tip.1 h.tip.2,ni,tip]
  simp
  omega

#print axioms Layout.chosen

theorem Layout.balance_iff (h : Layout T R C u y) (clear : ∀ z, C z=true → B z=true) :
    volume T A R = volume T B R ↔
    volume T B (limb T u y) + volume T B (siblings T u y) + blockedCount T A C =
      volume T A (limb T u y) + volume T A (siblings T u y) := by
  have eq : ∀ H, volume T H (minusRegion (minusRegion R C) (limb T u y)) =
      volume T H (siblings T u y) := by
    intro H
    apply List.countP_congr
    intro z vz
    rw [h.rest z vz]
  have sub := fun z hz => (h.centers z hz).2
  rw [volume_sub A R C sub,volume_sub B R C sub,
    volume_sub A _ _ h.branch,volume_sub B _ _ h.branch,eq,eq,
    center_fill (A:=A) clear]
  omega

theorem Layout.build (h : Layout T R C u y) (va : ValidHoles T.cutTree A) (pos : 1≤m)
    (cm : m≤T.vertices.countP (limb T u y)) (cg : g≤T.vertices.countP (siblings T u y))
    (sum : m+g+blockedCount T A C=volume T A (limb T u y)+volume T A (siblings T u y)) :
    ∃ B, ValidHoles T.cutTree B ∧ BalancedOn T A B R ∧ (∀ z, C z=true → B z=true) ∧
      ChosenGroups T A B u y m g := by
  let B := joint T A R C u y m g
  have clear : ∀ z, C z=true → B z=true := by
    intro z hz
    simp [B,joint,(h.centers z hz).2,hz]
  have choice := h.chosen A pos cm cg
  refine ⟨B,h.joint_valid va cm cg,⟨(h.balance_iff clear).mpr ?_,?_⟩,clear,choice⟩
  · simpa only [B,choice.countY,choice.countG] using
      (show volume T B (limb T u y)+volume T B (siblings T u y)+blockedCount T A C =
        volume T A (limb T u y)+volume T A (siblings T u y) by
          unfold B; rw [choice.countY,choice.countG,sum])
  · intro z hz
    simp [B,joint,hz]

#print axioms Layout.build

def adjustPrice (T : RootedTree) (A : Holes) (u y m g : Nat) :=
  (groupChoice T A (siblings T u y) u g).fee +
    (groupChoice T A (interior T u y) y (m-1)).fee

theorem ChosenGroups.exact {l} (h : ChosenGroups T A B u y m g)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (t : TollWitness T A B u y l) : innerBill T A B l=adjustPrice T A u y m g := by
  obtain ⟨p,del,_,fee⟩ := t
  rw [fee,del.choice_fee va vb h.cg h.peer,del.choice_fee va vb h.ci h.inner]
  rfl

#print axioms ChosenGroups.exact
end P2775Temporal
