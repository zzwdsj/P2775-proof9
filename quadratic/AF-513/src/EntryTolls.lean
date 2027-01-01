import PairTolls
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j : Nat} {A B : Holes} {p : PairList Nat}

def TollWitness (T : RootedTree) (A B : Holes) (u y : Nat) (l : List Nat) :=
  ∃ p, Delta A B p ∧ cost T.cutTree.distance p=totalBill T A B ∧
    innerBill T A B l = cost (groupToll T (siblings T u y) u) p +
      cost (groupToll T (interior T u y) y) p

theorem limb_below (vy : T.valid y) (cy : Child T.par T.root u y)
    (vx : T.valid x) (g : limb T u y x=true) : u∈T.anc x := by
  have m := (child_branch T vy cy.1 vx).mp (by rw [cy.2]; exact limb_true.mp g)
  apply (ancestor_properties T vx y m).2.2.2.subset
  rw [T.anc_step vy cy.1,cy.2]
  exact .tail _ (T.anc_self _)

theorem changed_valid (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (ne : A x≠B x) : T.valid x := by
  cases a : A x
  · exact vb _ (by cases b : B x <;> simp_all)
  exact va _ a

theorem RearBoard.child_tolls (h : RearBoard T s A [y] y B)
    (ns : s≠T.root) (cy : Child T.par T.root s y) (va : ValidHoles T.cutTree A) :
    TollWitness T A B s y [y] := by
  obtain ⟨a,r,eq,e,bal⟩ := h.chosen
  cases eq
  obtain ⟨p,del,fee,_⟩ := bal.attain va h.valid
  refine ⟨p,del,fee,(stem_nil e.1).inner_tolls ns e.2.1 cy (Nat.le_refl _) va h.valid
    (fun z hz => h.clear z (by simp at hz; simp [hz])) del fee ?_⟩
  intro z ne
  exact .inr (limb_below e.2.1 cy (changed_valid va h.valid ne)
    (by cases f : limb T s y z with
      | false => exact False.elim (ne (bal.outside z f))
      | true => rfl))

#print axioms RearBoard.child_tolls


theorem ProbeBoard.probe_tolls {D k} (h : ProbeBoard T s (T.par s) y A D B k)
    (ns : s≠T.root) (cy : Child T.par T.root s y) (va : ValidHoles T.cutTree A)
    (ha : A s=true) : TollWitness T D B s y [y] := by
  have vd := (h.donation.real h.edge va ha).2.1
  obtain ⟨p,del,fee,_⟩ := h.balanced.attain vd h.valid
  refine ⟨p,del,fee,(stem_nil h.edge.1).inner_tolls ns h.rear.2.1 cy (Nat.le_refl _) vd
    h.valid (by simpa using h.clear.2.1) del fee ?_⟩
  intro z ne
  apply Or.inr
  apply (back_anc h.edge.1 ns (changed_valid vd h.valid ne)).mp
  cases f : back T s (T.par s) z
  · exact False.elim (ne (h.balanced.outside _ f))
  · rfl

#print axioms ProbeBoard.probe_tolls

theorem RearBoard.deep_tolls {l} (h : RearBoard T s A (l++[u,y]) y B)
    (d : Deep T s l u) (cy : Child T.par T.root u y) (va : ValidHoles T.cutTree A) :
    TollWitness T A B u y (l++[u,y]) := by
  obtain ⟨a,r,eq,e,bal⟩ := h.chosen
  have v := Walk.valid_vertices h.walk e.1
  have sub : ∀ z∈s::(l++[u]), z∈s::(l++[u,y]) := by
    intro z hz
    simp at hz ⊢
    exact hz.imp_right (fun g => g.imp_right (fun f => Or.inl f))
  have vv := fun z hz => v z (sub z hz)
  have nu := (approach_end d.approach).2
  obtain ⟨p,del,fee,_⟩ := bal.attain va h.valid
  refine ⟨p,del,fee,?_⟩
  rw [show l++[u,y]=l++[u]++[y] by simp]
  apply (d.stem vv).inner_tolls nu (v y (by simp)) cy ((d.depths vv).2 s (.head _))
    va h.valid (fun z hz => h.clear z (sub z hz)) del fee
  intro z ne
  have inside : limb T s a z=true := by
    cases f : limb T s a z
    · exact False.elim (ne (bal.outside _ f))
    · rfl
  rcases (d.region vv (q:=[y]) (a:=a) (r:=r) (by simpa using eq)).mp inside with g|g
  · exact .inl (.tail _ (List.mem_append.mpr (.inl g)))
  exact .inr ((child_branch T (vv u (by simp)) nu (changed_valid va h.valid ne)).mp
    (limb_true.mp g))

#print axioms RearBoard.deep_tolls
end P2775Temporal
