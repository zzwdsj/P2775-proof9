import CountAxis
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {d : List Nat} {t : Nat}

def CountRoute (T : RootedTree) (s : Nat) (A : Holes) (d : List Nat) (y t : Nat)
    (P : List ParkEntry) :=
  ∃ need h H p D k Q J L, CountEntry T s A need d y h H p ∧ Donate T s A need D k ∧
    Good T y Q ∧ layers Q=layers P ∧ Routing T y Q J L ∧ SameFront T s J D ∧
    (∀ x, back T s (T.par s) x=true → H x=J x) ∧ p+k+travel T L≤t

theorem NetEntry.to_counts (e : NetEntry T s A d y B t)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (pk : Good T y P) (route : ExactRoute T.cutTree (ascent T y) (T.dep y) P B n) :
    CountRoute T s A d y (t+n) P := by
  cases e with
  | direct =>
    obtain ⟨L,g,le⟩ := exact_tagged.mp route
    exact ⟨_,_,_,_,_,_,_,_,_,.direct,.none,pk,rfl,g,fun _ _ => rfl,fun _ _ => rfl,by omega⟩
  | @child y B f cy b =>
    have vy := b.valid y (b.clear _ (by simp))
    have lay := shallow_layout vs ns vy cy
    have byy := b.clear y (by simp)
    have ax := (child_span vy cy ha).axis ns
    have bal := b.limb_balance (a:=y) (l:=[]) rfl
    have pos : 1≤volume T A (limb T s y) := by
      rw [bal.balance]
      exact List.countP_pos_iff.mpr ⟨y,vy,(Bool.and_eq_true _ _).mpr ⟨byy,lay.tip.2⟩⟩
    have gb : volume T B (siblings T s y)=volume T A (siblings T s y) := by
      symm
      apply volume_congr
      intro x hx
      simp only [siblings,peer0,minusRegion,Bool.and_eq_true,Bool.not_eq_true'] at hx
      exact bal.outside x hx.2
    obtain ⟨Q,L,q,levels,g,le⟩ := lay.snap va b.valid
      (bal.enlarge fun z m => (below_back vs ns vy cy m).1) ax byy (b.child_tolls ns cy va) pk route
    rw [← bal.balance,gb] at g le
    refine ⟨_,_,_,_,_,_,_,_,_,.child vy f cy pos,.none,q,levels,g,?_,fun _ _ => rfl,by omega⟩
    intro z hz
    simp [joint,back,limb_true.mpr ((front_level vs ns).mp hz)]
  | @probe y D B k ns np f cy b =>
    have vy := b.rear.2.1
    have lay := shallow_layout vs ns vy cy
    have ax := (child_span vy cy ha).axis ns
    have vd := (b.donation.real b.edge va ha).2.1
    have byy := b.clear.2.2
    let m := volume T B (limb T s y)
    let g := volume T B (siblings T s y)
    obtain ⟨same,fee,ey,eg⟩ := b.donation.shallow b.edge ns vy cy m g
    have total : m+g=volume T A (limb T s y)+volume T A (siblings T s y) := by
      have ds := (b.donation.rear b.edge s ((back_anc vs ns vs).mpr (T.anc_self _))).symm.trans ha
      have eq := (lay.balance_iff (B:=B) (by simpa using b.clear.2.1)).mp b.balanced.balance
      rw [shallow_blocked ds,Nat.add_zero] at eq
      rw [ey,eg]
      exact eq
    have pos : 1≤m := List.countP_pos_iff.mpr ⟨y,vy,(Bool.and_eq_true _ _).mpr ⟨byy,lay.tip.2⟩⟩
    obtain ⟨Q,L,q,levels,a,le⟩ := lay.snap vd b.valid b.balanced ax byy (b.probe_tolls ns cy va ha) pk route
    refine ⟨_,_,_,_,_,_,_,_,_,.probe vy np f cy pos (volume_cap _ _ _) (volume_cap _ _ _) total,
      b.donation.defer vs ns,q,levels,a,?_,same,?_⟩
    · intro z hz
      simp [joint,back,limb_true.mpr ((front_level vs ns).mp hz)]
    · rw [forkPrice,fee,crossingPrice]
      dsimp only [m,g]
      omega
  | @deep l u y B deep f cy b =>
    obtain ⟨a,r,head,_,bal⟩ := b.chosen
    have v := Walk.valid_vertices b.walk vs
    have vy := v y (by simp)
    have lay := deep.layout v head cy
    have ax := (child_span vy cy (b.clear u (by simp))).axis (approach_end deep.approach).2
    have byy := b.clear y (by simp)
    have pos : 1≤volume T B (limb T u y) := List.countP_pos_iff.mpr
      ⟨y,vy,(Bool.and_eq_true _ _).mpr ⟨byy,lay.tip.2⟩⟩
    have total := (lay.balance_iff (B:=B) (by
      intro z m
      apply b.clear
      simp [chainRegion] at m
      simp
      exact .inr (m.imp_right Or.inl))).mp bal.balance
    obtain ⟨Q,L,q,levels,g,le⟩ := lay.snap va b.valid bal ax byy (b.deep_tolls deep cy va) pk route
    refine ⟨_,_,_,_,_,_,_,_,_,.deep deep f cy b.walk head pos (volume_cap _ _ _) (volume_cap _ _ _) total,
      .none,q,levels,g,?_,fun _ _ => rfl,?_⟩
    · intro z hz
      have down : Descent T s (l++[u,y]) y := by simpa using deep.down (.last cy)
      rw [head] at down
      have ca : Child T.par T.root s a := by cases down <;> assumption
      have outside : limb T s a z=false := Bool.eq_false_iff.mpr (mt limb_true.mp
        (forward_outside vs ns (v a (by rw [head]; simp)) ca hz))
      simp [joint,outside]
    · rw [forkPrice,crossingPrice]
      omega

#print axioms NetEntry.to_counts

end P2775Temporal
