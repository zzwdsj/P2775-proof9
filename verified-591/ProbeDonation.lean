import RearPreparation
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}

inductive Donation (T : RootedTree) (s w : Nat) (A : Holes) :
    Holes → Nat → Prop where
  | free : A w=true → Donation T s w A A 0
  | take {v} : A w=false → A v=true → Inside T s w v →
      Donation T s w A (shift A (v,w)) (T.cutTree.distance v w)

theorem donation_only (h : Delta A B p) (bw : B w=true)
    (only : ∀ e∈p, e.2=w ∧ Inside T s w e.1) :
    Donation T s w A B (cost T.cutTree.distance p) := by
  have eq := exact_effect A B p h.well h.sources h.targets
  cases p with
  | nil =>
    change A=B at eq
    subst B
    exact .free bw
  | cons e l =>
    obtain ⟨rfl',ins⟩ := only e (.head _)
    have ends := h.ends (List.Mem.head _)
    cases l with
    | nil =>
      obtain ⟨v,x⟩ := e
      change x=w at rfl'
      subst x
      change shift A (v,w)=B at eq
      subst B
      simpa [cost] using Donation.take (T:=T) (s:=s) (w:=w) (v:=v) (A:=A)
        ends.2.1 ends.1.1 ins
    | cons f l =>
      exact False.elim (h.well.head.2.2.2.2 (List.mem_cons.mpr
        (.inl (rfl'.trans (only f (.tail _ (.head _))).1.symm))))

theorem Donation.real (h : Donation T s w A B n)
    (edge : T.cutTree.edge s w) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    Primitive T.cutTree n [w] ⟨s,A⟩ ⟨w,B⟩ ∧ ValidHoles T.cutTree B ∧ B w=true := by
  cases h with
  | free f => exact ⟨.robot edge ha f (.nil _),va,f⟩
  | @take v b f ins =>
    have av : T.cutTree.avoid s v w := same_branch_avoid_center ins (branch_self edge.2.2)
    have run := macro_exchange_real (rooted_connected T) (va v f) edge.2.1 av f b
    have ns := (endpoint_avoid av).1
    have nw := CutTree.edge_ne edge
    have diff : w≠v := by intro eq; subst v; rw [b] at f; contradiction
    have fw : shift A (v,w) w=true := by simp [shift,diff]
    have fs : shift A (v,w) s=true := by simp [shift,ns.symm,nw,ha]
    have go : Primitive T.cutTree 0 [w] ⟨s,shift A (v,w)⟩ ⟨w,shift A (v,w)⟩ :=
      .robot edge fs fw (.nil _)
    exact ⟨by simpa using run.append go,valid_after_shift va edge.2.1,fw⟩

structure ProbePrep (T : RootedTree) (s w y : Nat) (A H : Holes)
    (k : Nat) (p : PairList Nat) : Prop where
  edge : T.cutTree.edge s w
  rear : T.cutTree.edge s y
  outside : ¬Inside T s w y
  clear : H w=true ∧ H s=true ∧ H y=true
  valid : ValidHoles T.cutTree H
  prepare : ∃ D, Donation T s w A D k ∧ Delta D H p ∧
    ∀ e∈p, ¬Inside T s w e.1 ∧ ¬Inside T s w e.2

theorem ProbePrep.run {H k} (h : ProbePrep T s w y A H k p)
    (va : ValidHoles T.cutTree A) (ha : A s=true) :
    Primitive T.cutTree (k + cost T.cutTree.distance p) [w,s,y] ⟨s,A⟩ ⟨y,H⟩ := by
  obtain ⟨D,don,delta,out⟩ := h.prepare
  obtain ⟨first,vd,_⟩ := don.real h.edge va ha
  have mid := delta.run vd h.valid (s:=w) (fun e he =>
    avoid_outside_branch T.cutTree.compatible h.edge.2.2 (branch_self h.edge.2.2)
      (out e he).1 (out e he).2)
  obtain ⟨fw,fs,fy⟩ := h.clear
  have last : Primitive T.cutTree 0 [s,y] ⟨w,H⟩ ⟨y,H⟩ :=
    .robot (CutTree.edge_symm h.edge) fw fs (.robot h.rear fs fy (.nil _))
  simpa using (first.append mid).append last

theorem separate_donation (edge : T.cutTree.edge s w)
    (h : Delta A B p) (bw : B w=true)
    (same : ∀ e∈p, Inside T s w e.1 ↔ Inside T s w e.2)
    (front : ∀ e∈p, Inside T s w e.2 → e.2=w) :
    ∃ k r, k + cost T.cutTree.distance r = cost T.cutTree.distance p ∧
      ∃ D, Donation T s w A D k ∧ Delta D B r ∧
        ∀ e∈r, ¬Inside T s w e.1 ∧ ¬Inside T s w e.2 := by
  obtain ⟨a,r,perm,early,late⟩ := split_pairs p (fun e => Inside T s w e.2)
  have f := (h.permute perm).factor
  have out : ∀ e∈r, ¬Inside T s w e.1 ∧ ¬Inside T s w e.2 := by
    intro e he
    have iff := same e (perm.mem_iff.mpr (List.mem_append.mpr (.inr he)))
    exact ⟨fun g => late e he (iff.mp g),late e he⟩
  have dw : execute A a w=true := by
    cases eq : execute A a w with
    | true => rfl
    | false =>
      obtain ⟨e,he,ew⟩ := List.mem_map.mp ((f.2.targets w).mpr ⟨eq,bw⟩)
      exact False.elim ((out e he).2 (ew.symm ▸ branch_self edge.2.2))
  refine ⟨cost T.cutTree.distance a,r,by rw [cost_perm _ perm,cost_append],
    execute A a,donation_only f.1 dw ?_,f.2,out⟩
  intro e he
  have g := perm.mem_iff.mpr (List.mem_append.mpr (.inl he))
  exact ⟨front e g (early e he),(same e g).mpr (early e he)⟩

#print axioms separate_donation
#print axioms ProbePrep.run
end P2775Temporal
