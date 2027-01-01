import NetPreparation
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

def crossingPrice (T : RootedTree) (A H : Holes) (u y : Nat) :=
  net (volume T A (limb T u y)) (volume T H (limb T u y))

def innerBill (T : RootedTree) (A H : Holes) (d : List Nat) :=
  ((otherEdges T d).map (edgeBill T A H)).sum

theorem RearBoard.deep_bill {l H} (h : RearBoard T s A (l++[u,y]) y H)
    (d : Deep T s l u) (cy : Child T.par T.root u y)
    (vs : T.valid s) (va : ValidHoles T.cutTree A) :
    totalBill T A H = chainPrice T A s l u + crossingPrice T A H u y +
      innerBill T A H (l++[u,y]) := by
  obtain ⟨p,hp,_⟩ := h.attain va
  exact deep_price d cy hp vs va

theorem RearBoard.child_bill_zero {H} (h : RearBoard T s A [y] y H)
    (cy : Child T.par T.root s y) :
    crossingPrice T A H s y=0 ∧ totalBill T A H=innerBill T A H [y] := by
  obtain ⟨a,l,eq,e,b⟩ := h.chosen
  cases eq
  have valid := Walk.valid_vertices h.walk e.1
  rw [split_bill (.last cy) valid]
  simp [edgeBill,child_bill e.2.1 cy,crossingPrice,innerBill,b.balance,net]

theorem ProbeBoard.probe_bill {D H k} (h : ProbeBoard T s w y A D H k)
    (cy : Child T.par T.root s y) :
    totalBill T D H = crossingPrice T A H s y + innerBill T D H [y] := by
  have vy := h.rear.2.1
  have valid : ∀ z∈s::[y], T.valid z := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact h.edge.1
    · exact vy
  have eq : volume T A (limb T s y) = volume T D (limb T s y) := by
    apply volume_congr
    intro z hz
    have ne : y≠w := fun g => h.outside (g.symm ▸ branch_self h.edge.2.2)
    have out := branch_disjoint T.cutTree.compatible h.rear.2.2 h.edge.2.2
      (sep_valid (T:=T.cutTree) vy h.edge.2.1 ne) z (limb_true.mp hz)
    apply h.donation.rear h.edge
    simp [back,Bool.eq_false_iff.mpr (mt limb_true.mp out)]
  rw [split_bill (.last cy) valid]
  simp [edgeBill,child_bill vy cy,crossingPrice,innerBill,eq]

#print axioms RearBoard.deep_bill
#print axioms RearBoard.child_bill_zero
#print axioms ProbeBoard.probe_bill

-- Only the board and the conserved component remain. The donation is already paid here.
inductive NetEntry (T : RootedTree) (s : Nat) (A : Holes) :
    List Nat → Nat → Holes → Nat → Prop where
  | direct : NetEntry T s A [] s A 0
  | child {a H} : ForkAt T s a → Child T.par T.root s a →
      RearBoard T s A [a] a H → NetEntry T s A [a] a H (innerBill T A H [a])
  | probe {a D H k} : s≠T.root → T.par s≠T.root → (∀ b, ForkAt T s b) →
      Child T.par T.root s a → ProbeBoard T s (T.par s) a A D H k →
      NetEntry T s A [T.par s,s,a] a H (k + (crossingPrice T A H s a + innerBill T D H [a]))
  | deep {l u a H} : Deep T s l u → ForkAt T u a → Child T.par T.root u a →
      RearBoard T s A (l++[u,a]) a H → NetEntry T s A (l++[u,a]) a H
        (chainPrice T A s l u + crossingPrice T A H u a + innerBill T A H (l++[u,a]))

theorem PreparedEntry.lower {d H} (h : PreparedEntry T s A d y H n)
    (vs : T.valid s) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    ∃ k, NetEntry T s A d y H k ∧ k≤n := by
  cases h with
  | direct => exact ⟨_,.direct,Nat.le_refl _⟩
  | child f c h =>
    have b := h.board va
    refine ⟨_,.child f c b,?_⟩
    rw [← (b.child_bill_zero c).2]
    exact h.delta.tree_bill va h.valid
  | probe ne np f c h =>
    obtain ⟨D,b,le⟩ := h.board va ha
    rw [b.probe_bill c] at le
    exact ⟨_,.probe ne np f c b,Nat.add_le_add_left le _⟩
  | deep d f c h =>
    have b := h.board va
    refine ⟨_,.deep d f c b,?_⟩
    rw [← b.deep_bill d c vs va]
    exact h.delta.tree_bill va h.valid

theorem NetEntry.attain {d H} (h : NetEntry T s A d y H n)
    (vs : T.valid s) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    PreparedEntry T s A d y H n := by
  cases h with
  | direct => exact .direct
  | child f c b =>
    obtain ⟨p,hp,fee⟩ := b.attain va
    rw [← (b.child_bill_zero c).2,← fee]
    exact .child f c hp
  | probe ne np f c b =>
    obtain ⟨p,hp,fee⟩ := b.attain va ha
    rw [← b.probe_bill c,← fee]
    exact .probe ne np f c hp
  | deep d f c b =>
    obtain ⟨p,hp,fee⟩ := b.attain va
    rw [← b.deep_bill d c vs va,← fee]
    exact .deep d f c hp

def NetBudget (T : RootedTree) (w : World) (L : Nat) :=
  ∃ d y H i P j, NetEntry T w.robot w.holes d y H i ∧
    ValidParks T.cutTree (ascent T y) (T.dep y) 0 P ∧
    ExactRoute T.cutTree (ascent T y) (T.dep y) P H j ∧
    i + d.length + j + T.dep y + 2*P.length ≤ L

theorem net_budget_iff {w : World} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true) (L : Nat) :
    SolvesWithin T w L ↔ w.robot=T.root ∨ (w.robot≠T.root ∧ NetBudget T w L) := by
  rw [prepared_budget_iff hr valid free]
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨d,y,H,i,P,j,h,parks,route,fee⟩
    obtain ⟨k,b,le⟩ := h.lower hr valid free
    exact ⟨d,y,H,k,P,j,b,parks,route,by omega⟩
  · rintro ⟨d,y,H,i,P,j,h,parks,route,fee⟩
    exact ⟨d,y,H,i,P,j,h.attain hr valid free,parks,route,fee⟩

#print axioms PreparedEntry.lower
#print axioms NetEntry.attain
#print axioms net_budget_iff

end P2775Temporal
