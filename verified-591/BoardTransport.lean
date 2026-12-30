import SideTransport
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {l : List Nat} {m g : Nat} {C V : Region}

theorem Layout.unchanged (layout : Layout T V C u y) (vb : ValidHoles T.cutTree B)
    (old : BalancedOn T A B V) (new : BalancedOn T A H V)
    (clear : ∀ x, C x=true → H x=true) {x : Nat} (free : B x=true)
    (out : limb T u y x≠true) (off : siblings T u y x≠true) : H x=true := by
  by_cases inV : V x=true
  · by_cases c : C x=true
    · exact clear _ c
    apply False.elim
    apply off
    rw [← layout.rest x (vb _ free)]
    simp [minusRegion,inV,c,out]
  have no := Bool.eq_false_iff.mpr inV
  exact (new.outside _ no).symm.trans ((old.outside _ no).trans free)

theorem TollWitness.transport (toll : TollWitness T A B u y l)
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B) (vh : ValidHoles T.cutTree H)
    (ax : Axis T y u 1) (tip : B y=true)
    (ch : ChosenGroups T A H u y (volume T B (limb T u y)) (volume T B (siblings T u y)))
    (same : ∀ x, B x=true → limb T u y x≠true → siblings T u y x≠true → H x=true)
    (pk : Good T y P) (route : ExactRoute T.cutTree (ascent T y) (T.dep y) P B n) :
    ∃ Q N, Good T y Q ∧ layers Q=layers P ∧ Routing T y Q H N ∧
      adjustPrice T A u y (volume T B (limb T u y)) (volume T B (siblings T u y)) +
        travel T N ≤ innerBill T A B l + n := by
  obtain ⟨p,del,_,eq⟩ := toll
  obtain ⟨L,a,bill⟩ := exact_tagged.mp route
  obtain ⟨M,b,turn⟩ := a.turn pk del va vb ax tip ch
  have vj : ValidHoles T.cutTree (turnBoard T u y B H) := by
    intro x free
    unfold turnBoard at free
    split at free
    · exact vh x free
    · exact vb x free
  obtain ⟨Q,N,q,levels,g,peer⟩ := b.side_exchange (C:=siblings T u y) (r:=1) pk ax.vy del va vb vj
    (fun _ _ m => ax.side m)
    (by
      intro x m
      have no : limb T u y x≠true := fun t => by
        have := (ax.sibling.mp m).1
        have := ax.zero.mp t
        omega
      simp [turnBoard,no])
    (by
      intro x free off
      unfold turnBoard at free
      split at free
      · exact free
      · rename_i no; exact same _ free no off)
    (by rw [ax.top]; exact ch.peer)
  rw [ax.top] at peer
  refine ⟨Q,N,q,levels,g,?_⟩
  rw [adjustPrice,eq]
  omega

theorem Donation.align {k} (don : Donation T s (T.par s) A D k)
    (edge : T.cutTree.edge s (T.par s)) (ns : s≠T.root) (vy : T.valid y)
    (cy : Child T.par T.root s y) (ch : ChosenGroups T A H s y m g) :
    ChosenGroups T D H s y m g ∧ adjustPrice T A s y m g=adjustPrice T D s y m g ∧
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
  refine ⟨⟨ch.cm,ch.cg,ch.ci,?_,?_,ch.countY,ch.countG,ch.tip⟩,?_,volume_congr ey,volume_congr eg⟩
  · rw [← choice_congr ei]; exact ch.inner
  · rw [← choice_congr eg]; exact ch.peer
  · rw [adjustPrice,adjustPrice,choice_congr ei,choice_congr eg]

#print axioms Layout.unchanged
#print axioms TollWitness.transport
#print axioms Donation.align

end P2775Temporal
