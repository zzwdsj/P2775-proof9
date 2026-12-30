import CenterSwap
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}

-- h is the layer of s relative to the turn y, i.e. d+1.
structure RearSpan (T : RootedTree) (y s h : Nat) (A : Holes) : Prop where
  start : T.valid y
  positive : 0<h
  limit : h≤T.dep y
  top : ascent T y h=s
  free : ∀ i, 0<i → i≤h → A (ascent T y i)=true
  narrow : ∀ r z, Parking T.cutTree (ascent T y) (T.dep y) r z → 1<r → r<h → False

theorem Deep.climb {l} (d : Deep T s l u) (atU : ascent T y j=u) :
    ascent T y (j+l.length+1)=s ∧
    (∀ i, j≤i → i≤j+l.length+1 → ascent T y i∈s::(l++[u])) ∧
    ∀ r z, Parking T.cutTree (ascent T y) (T.dep y) r z → j<r → r<j+l.length+1 → False := by
  induction d generalizing j with
  | @first u _ c =>
    have e : ascent T y (j+1)=s := by rw [ascent,atU,c.2]
    refine ⟨e,?_,?_⟩
    · intro i hi hi'
      simp only [List.length_nil] at hi'
      rcases show i=j ∨ i=j+1 by omega with rfl|rfl <;> simp [atU,e]
    · simp only [List.length_nil]
      intros; omega
  | @next l u v d c nf ih =>
    have prev : ascent T y (j+1)=u := by rw [ascent,atU,c.2]
    obtain ⟨eq,mem,nar⟩ := ih prev
    rw [List.length_append,List.length_singleton,show j+(l.length+1)+1=j+1+l.length+1 by omega]
    refine ⟨eq,?_,?_⟩
    · intro i lo hi
      by_cases b : i=j
      · simp [b,atU]
      have g := mem i (by omega) hi
      simp at g ⊢
      exact g.imp_right (fun q => q.imp_right Or.inl)
    · intro r z park lo hi
      by_cases b : r=j+1
      · subst r
        have side : Child T.par T.root (ascent T y (j+1)) z :=
          (cut_edge_to_rooted T park.edge).2.2.resolve_left fun p => park.offRight p.2.symm
        rw [prev] at side
        apply nf
        exact ⟨z,park.edge.2.1,side,by simpa only [Nat.add_sub_cancel,atU] using park.offLeft⟩
      · exact nar r z park (by omega) hi

theorem Deep.span {l H} (d : Deep T s l u) (cy : Child T.par T.root u y)
    (g : RearBoard T s A (l++[u,y]) y H) :
    RearSpan T y s (l.length+2) H := by
  have val : ∀ z∈s::(l++[u,y]), T.valid z := fun z m => g.valid z (g.clear z m)
  have vy := val y (by simp)
  have step := T.depth_step y vy cy.1
  rw [cy.2] at step
  have dep := (d.depths (by
    intro z hz
    apply val
    simp at hz ⊢
    exact hz.imp_right (fun e => e.imp_right Or.inl))).1
  obtain ⟨eq,mem,nar⟩ := d.climb (y:=y) (j:=1) cy.2
  rw [show l.length+2=1+l.length+1 by omega]
  refine ⟨vy,by omega,by omega,eq,?_,nar⟩
  intro i lo hi
  apply g.clear
  have m := mem i lo hi
  simp at m ⊢
  exact m.imp_right (fun e => e.imp_right Or.inl)

theorem child_span (vy : T.valid y) (cy : Child T.par T.root s y) (hs : A s=true) :
    RearSpan T y s 1 A := by
  have dep := T.depth_step y vy cy.1
  refine ⟨vy,by decide,by omega,cy.2,?_,?_⟩
  · intro i lo hi
    rw [show i=1 by omega,show ascent T y 1=s from cy.2]
    exact hs
  · intros; omega

theorem NetEntry.span {l H} (a : NetEntry T s A l y H n) (ne : y≠s) :
    ∃ h, RearSpan T y s h H := by
  cases a with
  | direct => contradiction
  | child _ c g => exact ⟨1,child_span (g.valid y (g.clear y (by simp))) c (g.clear s (by simp))⟩
  | probe _ _ _ c g => exact ⟨1,child_span g.rear.2.1 c g.clear.2.1⟩
  | deep d _ c g => exact ⟨_,d.span c g⟩

-- CHECKPOINT NetEntry.span 从三种真实非直接入口推出整段中心原空，严格中间层无停车。
#print axioms Deep.climb
#print axioms NetEntry.span
end P2775Temporal
