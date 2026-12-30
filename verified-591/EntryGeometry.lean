import EntryTransport
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}

theorem port_preserved (vs : T.valid s) (ne : s≠T.root)
    {x z} (av : T.cutTree.avoid s x z) :
    portColor T s s vs ne x = portColor T s s vs ne z := by
  obtain ⟨nx,nz⟩ := endpoint_avoid av
  obtain ⟨ex,bx⟩ := port_is_branch (T:=T) (s:=s) (hv:=vs) (hnv:=ne) nx
  obtain ⟨ez,bz⟩ := port_is_branch (T:=T) (s:=s) (hv:=vs) (hnv:=ne) nz
  have cut := cut_from_metric T.cutTree.compatible (CutTree.edge_symm ex).2.2
  have h := cut.within s x z (.inr rfl) av
  have bz' := (edgeSide_true _ _ _ z).mp (h.symm.trans ((edgeSide_true _ _ _ x).mpr bx))
  apply Classical.byContradiction
  intro diff
  exact branch_disjoint T.cutTree.compatible ex.2.2 ez.2.2
    (sep_valid (T:=T.cutTree) ex.2.1 ez.2.1 diff) z bz' bz

def Inside (T : RootedTree) (s a x : Nat) := Branch T.cutTree.cuts s a x

theorem branch_iff_of_avoid {a x z}
    (e : T.cutTree.edge s a) (av : T.cutTree.avoid s x z) :
    Inside T s a x ↔ Inside T s a z := by
  have h := (cut_from_metric T.cutTree.compatible (CutTree.edge_symm e).2.2).within
    s x z (.inr rfl) av
  unfold Inside
  rw [← edgeSide_true,← edgeSide_true,h]

theorem stationary_components (vs : T.valid s) (ne : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hb : B s=true)
    (run : Primitive T.cutTree n [] ⟨s,A⟩ ⟨s,B⟩) :
    ∃ p, Delta A B p ∧ cost T.cutTree.distance p ≤ n ∧
      ∀ e∈p, T.cutTree.avoid s e.1 e.2 := by
  obtain ⟨q,hq,fee,col⟩ := entry_delta run vs va (portColor T s s vs ne)
    (by intro r hr; simp at hr; subst r; exact fun _ _ h => port_preserved vs ne h)
  refine ⟨q,hq,fee,?_⟩
  intro e he
  change Delta A B q at hq
  have h := hq.ends he
  exact same_port_avoid (fun eq => by have := h.1.2; rw [eq,hb] at this; contradiction)
    (fun eq => by have := h.2.1; rw [eq,ha] at this; contradiction) (col e he)


theorem descent_simple {d} (down : Descent T s d y)
    (valid : ∀ x∈s::d, T.valid x) :
    (s::d).Nodup ∧ ∀ x∈d, T.dep s < T.dep x := by
  induction down with
  | @last s a c =>
    have h := T.depth_step a (valid a (by simp)) c.1
    rw [c.2] at h
    have ne : s≠a := by intro eq; rw [eq] at h; omega
    simp [ne,h]
  | @more s a d y c _ ih =>
    have h := T.depth_step a (valid a (by simp)) c.1
    rw [c.2] at h
    obtain ⟨nd,lt⟩ := ih (fun x hx => valid x (.tail _ hx))
    have all : ∀ x∈a::d, T.dep s < T.dep x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|g
      · omega
      · have := lt x g; omega
    exact ⟨List.nodup_cons.mpr ⟨fun g => Nat.lt_irrefl _ (all s g),nd⟩,all⟩

theorem probe_components (edge : T.cutTree.edge s w)
    (va : ValidHoles T.cutTree A)
    (run : Primitive T.cutTree n [w] ⟨s,A⟩ ⟨w,B⟩) :
    ∃ p, Delta A B p ∧ cost T.cutTree.distance p ≤ n ∧
      ∀ e∈p, Inside T s w e.1 ↔ Inside T s w e.2 := by
  let L := edgeSide T.cutTree.cuts w s
  have cut := cut_from_metric T.cutTree.compatible (CutTree.edge_symm edge).2.2
  obtain ⟨p,h,b,c⟩ := entry_delta run edge.1 va (fun x => (L x).toNat)
    (by
      intro r hr x z av
      have pos : r=w ∨ r=s := by simp at hr; exact hr.symm
      exact congrArg Bool.toNat (cut.within _ _ _ pos av))
  refine ⟨p,h,b,?_⟩
  intro e he
  have eq : L e.1 = L e.2 := by
    have := c e he
    cases h1 : L e.1 <;> cases h2 : L e.2 <;> simp [h1,h2] at this ⊢
  unfold Inside
  rw [← edgeSide_true,← edgeSide_true]
  exact congrArg (· = true) eq |>.to_iff

theorem Delta.delay {q} (h : Delta A B (p++q))
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B)
    (safe : ∀ e∈q, T.cutTree.avoid y e.1 e.2) :
    Primitive T.cutTree (cost T.cutTree.distance q) [] ⟨y,execute A p⟩ ⟨y,B⟩ ∧
    ∀ x, B x=true → (∀ e∈q, e.2≠x) → execute A p x=true := by
  refine ⟨h.factor.2.run (h.mid_valid va vb) vb safe,?_⟩
  intro x bx no
  cases eq : execute A p x with
  | true => rfl
  | false =>
    obtain ⟨e,he,ex⟩ := List.mem_map.mp ((h.factor.2.targets x).mpr ⟨eq,bx⟩)
    exact False.elim (no e he ex)

#print axioms stationary_components
#print axioms probe_components
end P2775Temporal
