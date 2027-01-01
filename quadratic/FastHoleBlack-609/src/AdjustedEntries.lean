import ForkLayout
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j : Nat} {A B : Holes} {p : PairList Nat}

variable {m g : Nat}

theorem Deep.adjusted {l} (d : Deep T s l u) (cy : Child T.par T.root u y)
    (walk : Walk T.cutTree.edge s (l++[u,y]) y) (vs : T.valid s)
    (va : ValidHoles T.cutTree A) (ha : A s=true)
    (pos : 1≤m) (cm : m≤T.vertices.countP (limb T u y))
    (cg : g≤T.vertices.countP (siblings T u y))
    (sum : m+g+blockedCount T A (chainRegion l u)=
      volume T A (limb T u y)+volume T A (siblings T u y)) :
    ∃ B, RearBoard T s A (l++[u,y]) y B ∧ ChosenGroups T A B u y m g ∧
      innerBill T A B (l++[u,y])=adjustPrice T A u y m g := by
  have v := Walk.valid_vertices walk vs
  obtain ⟨a,r,head⟩ : ∃ a r, l++[u,y]=a::r := by
    cases l <;> exact ⟨_,_,rfl⟩
  have e : T.cutTree.edge s a := by rw [head] at walk; cases walk; assumption
  obtain ⟨H,vh,b,c,k⟩ := (d.layout v head cy).build va pos cm cg sum
  have board : RearBoard T s A (l++[u,y]) y H := by
    refine ⟨walk,?_,vh,a,r,head,e,b⟩
    intro z hz
    simp at hz
    rcases hz with rfl|h|rfl|rfl
    · rw [← b.outside _ (Bool.eq_false_iff.mpr (mt limb_true.mp (center_not_branch _ _ _)))]
      exact ha
    · exact c _ (by simp [chainRegion,h])
    · exact c _ (by simp [chainRegion])
    · exact k.tip
  exact ⟨H,board,k,k.exact va vh (board.deep_tolls d cy va)⟩

#print axioms Deep.adjusted

theorem shallow_blocked (ha : A s=true) : blockedCount T A (· == s) = 0 := by
  apply List.countP_eq_zero.mpr
  intro x _
  by_cases e : x=s <;> simp [e,ha]

theorem choice_same {R : Region} (r : Nat) :
    (groupChoice T A R r (volume T A R)).holes.Perm (points T A R) := by
  have eq : volume T A R=(points T A R).length := by
    rw [volume,List.countP_eq_length_filter]; rfl
  simp only [eq,groupChoice,adjustGroup,Nat.le_refl,if_true,Nat.sub_self,List.drop_zero]
  exact nearest_perm _ _

theorem child_adjusted (vs : T.valid s) (ns : s≠T.root) (vy : T.valid y)
    (cy : Child T.par T.root s y) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (pos : 1≤volume T A (limb T s y)) :
    let m := volume T A (limb T s y)
    let g := volume T A (siblings T s y)
    ∃ B, RearBoard T s A [y] y B ∧ ChosenGroups T A B s y m g ∧
      innerBill T A B [y]=adjustPrice T A s y m g := by
  have layout := shallow_layout vs ns vy cy
  obtain ⟨H,vh,b,c,k⟩ := layout.build va pos (volume_cap _ _ _)
    (volume_cap T A (siblings T s y)) (by rw [shallow_blocked ha,Nat.add_zero])
  have e := child_edge T vs vy cy
  have board : RearBoard T s A [y] y H := by
    refine ⟨.cons e (.nil _),?_,vh,y,[],rfl,e,k.countY.symm,?_⟩
    · intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact c _ (by simp)
      · exact k.tip
    · intro z hz
      by_cases diff : A z=H z
      · exact diff
      have vz := changed_valid va vh diff
      by_cases eq : z=s
      · subst z
        exact ha.trans (c _ (by simp)).symm
      cases f : back T s (T.par s) z
      · exact b.outside _ f
      have mem : siblings T s y z=true := by simp [siblings,peer0,minusRegion,f,eq,hz]
      have perm := k.peer.trans (choice_same _)
      apply Bool.eq_iff_iff.mpr
      simpa [points,mem,show z∈T.vertices from vz] using (perm.mem_iff (a:=z)).symm
  exact ⟨H,board,k,k.exact va vh (board.child_tolls ns cy va)⟩

#print axioms child_adjusted

theorem choice_congr {R : Region} (eq : ∀ z, R z=true → A z=B z) (r n : Nat) :
    groupChoice T A R r n=groupChoice T B R r n := by
  have same : ∀ f : Bool → Bool, points T (fun z => f (A z)) R =
      points T (fun z => f (B z)) R := by
    intro f
    unfold points
    congr 1
    funext z
    cases h : R z <;> simp [h]
    rw [eq _ h]
  unfold groupChoice
  rw [same (fun x => x),same (fun x => !x)]

theorem Donation.adjusted {D k} (don : Donation T s (T.par s) A D k)
    (edge : T.cutTree.edge s (T.par s)) (ns : s≠T.root) (vy : T.valid y)
    (cy : Child T.par T.root s y) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (pos : 1≤m) (cm : m≤T.vertices.countP (limb T s y))
    (cg : g≤T.vertices.countP (siblings T s y))
    (sum : m+g=volume T A (limb T s y)+volume T A (siblings T s y)) :
    ∃ B, ProbeBoard T s (T.par s) y A D B k ∧ ChosenGroups T A B s y m g ∧
      innerBill T D B [y]=adjustPrice T A s y m g := by
  have vs := edge.1
  have layout := shallow_layout vs ns vy cy
  obtain ⟨_,vd,dw⟩ := don.real edge va ha
  have ds := (don.rear edge s ((back_anc vs ns vs).mpr (T.anc_self _))).symm.trans ha
  have ey : ∀ z, limb T s y z=true → A z=D z := fun z hz =>
    don.rear edge z (below_back vs ns vy cy hz).1
  have eg : ∀ z, siblings T s y z=true → A z=D z := by
    intro z hz
    simp only [siblings,peer0,minusRegion,Bool.and_eq_true] at hz
    exact don.rear edge z hz.1.1
  have ei : ∀ z, interior T s y z=true → A z=D z :=
    fun z hz => ey z ((Bool.and_eq_true _ _).mp hz).1
  rw [volume_congr ey,volume_congr eg] at sum
  obtain ⟨H,vh,b,c,h⟩ := layout.build vd pos cm cg (by rw [shallow_blocked ds,Nat.add_zero,sum])
  have out : back T s (T.par s) (T.par s)=false := by
    simp [back,limb_true.mpr (branch_self edge.2.2)]
  have no : ¬Inside T s (T.par s) y := by
    have a := (below_back vs ns vy cy layout.tip.2).1
    simpa [back,Bool.eq_false_iff,limb_true] using a
  have board : ProbeBoard T s (T.par s) y A D H k :=
    ⟨edge,child_edge T vs vy cy,no,⟨(b.outside _ out).symm.trans dw,c _ (by simp),h.tip⟩,vh,don,b⟩
  refine ⟨H,board,⟨cm,cg,h.ci,?_,?_,h.countY,h.countG,h.tip⟩,?_⟩
  · rw [choice_congr ei]; exact h.inner
  · rw [choice_congr eg]; exact h.peer
  · rw [h.exact vd vh (board.probe_tolls ns cy va ha),adjustPrice,adjustPrice,
      choice_congr ei,choice_congr eg]

#print axioms Donation.adjusted
end P2775Temporal
