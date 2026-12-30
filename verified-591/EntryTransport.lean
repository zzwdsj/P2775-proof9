import Truncation
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}

structure Delta (A B : Holes) (p : PairList Nat) : Prop where
  well : Well p
  sources : ∀ x, x∈src p ↔ A x=true ∧ B x=false
  targets : ∀ x, x∈dst p ↔ A x=false ∧ B x=true

theorem recost_positions {U : CutTree} {o l q t}
    (h : Trace U.distance U.avoid U.edge o l q t) (c : Nat → Nat) (k : Nat)
    (ok : ∀ r∈q.robot::l, ∀ x y, U.avoid r x y → c x=c y) :
    Trace (penalized U.distance c k) U.avoid U.edge o l q t := by
  induction h with
  | nil => exact .nil _
  | @exchange r a e o l t ne hx hy ex ey av _ ih =>
    have eq : U.distance e.1 e.2 = penalized U.distance c k e.1 e.2 := by
      simp [penalized,ok r (.head _) _ _ av]
    rw [eq]
    exact .exchange ne hx hy ex ey av (ih ok)
  | robot edge x y _ ih =>
    exact .robot edge x y (ih fun r hr => ok r (.tail _ hr))
theorem entry_delta {l : List Nat} {t : World}
    (h : Primitive T.cutTree n l ⟨s,A⟩ t) (vs : T.valid s)
    (va : ValidHoles T.cutTree A) (color : Nat → Nat)
    (ok : ∀ r∈s::l, ∀ x y, T.cutTree.avoid r x y → color x=color y) :
    ∃ q, Delta A t.holes q ∧ cost T.cutTree.distance q ≤ n ∧
      ∀ e∈q, color e.1=color e.2 := by
  let d := T.cutTree.distance
  let o := n
  let d' := penalized d color (o+1)
  have diag := dist_diag T.cutTree.cuts
  have triangle := dist_triangle T.cutTree.cuts
  obtain ⟨L,nd,aset⟩ := holes_list T A va
  have old' := recost_positions (primitive_as_macro h vs) color (o+1) ok
  rcases matching_of_plan (penalized_diag d diag color (o+1))
    (penalized_triangle d triangle color (o+1)) old'.counted L nd aset with
    ⟨B,p,hB,bset,hps,hpt,hcost⟩
  rcases prune_common d' (penalized_diag d diag color (o+1))
    (penalized_triangle d triangle color (o+1)) p
    (hps.nodup_iff.mpr nd) (hpt.nodup_iff.mpr hB) with ⟨q,hq1,hq2,hs,ht,hqc⟩
  have ds : ∀ x, x∈src q ↔ A x=true ∧ t.holes x=false := by
    intro x; rw [hs x,hps.mem_iff,hpt.mem_iff,←holeSet_true L x,←holeSet_false B x,aset,bset]
  have dt : ∀ x, x∈dst q ↔ A x=false ∧ t.holes x=true := by
    intro x; rw [ht x,hps.mem_iff,hpt.mem_iff,←holeSet_false L x,←holeSet_true B x,aset,bset]
    exact and_comm
  have well : Well q := by
    refine ⟨hq1,hq2,?_⟩
    intro x hx hy
    have f := ((ds x).mp hx).1
    have g := ((dt x).mp hy).1
    rw [f] at g; contradiction

  change cost d' p≤o at hcost
  refine ⟨q,⟨well,ds,dt⟩,Nat.le_trans (cost_original_le d color (o+1) q)
    (Nat.le_trans hqc hcost),?_⟩
  intro e he
  apply Classical.byContradiction; intro hne
  have bound := cost_pair_le d' q e he
  change d e.1 e.2 + (if color e.1=color e.2 then 0 else o+1) ≤ cost d' q at bound
  rw [if_neg hne] at bound
  omega


theorem Delta.ends (h : Delta A B p) {e} (he : e∈p) :
    (A e.1=true ∧ B e.1=false) ∧ (A e.2=false ∧ B e.2=true) :=
  ⟨(h.sources _).mp (List.mem_map.mpr ⟨e,he,rfl⟩),
   (h.targets _).mp (List.mem_map.mpr ⟨e,he,rfl⟩)⟩

theorem Delta.permute (h : Delta A B p) {q} (hp : p.Perm q) : Delta A B q :=
  ⟨h.well.of_perm hp,fun x => (hp.map Prod.fst).mem_iff.symm.trans (h.sources x),
   fun x => (hp.map Prod.snd).mem_iff.symm.trans (h.targets x)⟩

theorem run_batch (va : ValidHoles T.cutTree A) (hp : Well p)
    (rd : Ready A p) (vd : ∀ x∈dst p, T.valid x)
    (safe : ∀ e∈p, T.cutTree.avoid s e.1 e.2) :
    Primitive T.cutTree (cost T.cutTree.distance p) [] ⟨s,A⟩ ⟨s,execute A p⟩ := by
  classical
  let c := fun x => if T.cutTree.valid x then 0 else 1
  have cv : ∀ x, c x=0 ↔ T.cutTree.valid x := by
    intro x; by_cases h : T.cutTree.valid x <;> simp [c,h]
  let k := cost T.cutTree.distance p
  have vs : ∀ x∈src p, T.cutTree.valid x := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact va _ (rd e he).1
  refine guarded_macro_real (rooted_connected T) c cv k ?_ va (Nat.le_refl _)
  have h := execute_trace (d:=penalized T.cutTree.distance c (k+1))
    (adj:=T.cutTree.edge) (avoid:=T.cutTree.avoid) s A p hp rd
    (fun e he => ⟨(endpoint_avoid (safe e he)).1,(endpoint_avoid (safe e he)).2,safe e he⟩)
  rw [valid_pair_cost c cv k p vs vd] at h
  exact h

theorem Delta.run (h : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) (safe : ∀ e∈p, T.cutTree.avoid s e.1 e.2) :
    Primitive T.cutTree (cost T.cutTree.distance p) [] ⟨s,A⟩ ⟨s,B⟩ := by
  have rd : Ready A p := fun e he => ⟨(h.ends he).1.1,(h.ends he).2.1⟩
  have run := run_batch va h.well rd (fun x hx => vb x ((h.targets x).mp hx).2) safe
  rwa [exact_effect A B p h.well h.sources h.targets] at run

theorem Delta.factor {q} (h : Delta A B (p++q)) :
    Delta A (execute A p) p ∧ Delta (execute A p) B q := by
  have hp := h.well.sub (List.sublist_append_left p q)
  have S := h.sources
  have D := h.targets
  change ∀ x, x∈src (p++q) ↔ _ at S
  simp only [src,dst,List.map_append,List.mem_append] at S D
  change ∀ x, x∈src p ∨ x∈src q ↔ A x=true ∧ B x=false at S
  change ∀ x, x∈dst p ∨ x∈dst q ↔ A x=false ∧ B x=true at D
  refine ⟨⟨hp,?_,?_⟩,⟨h.well.sub (List.sublist_append_right p q),?_,?_⟩⟩ <;>
    intro x <;> specialize S x <;> specialize D x <;>
    by_cases a : x∈src p
  all_goals
    first
    | have eq := execute_src A p hp a
      have ab := S.mp (.inl a)
      have nq : x∉src q := fun hx => (h.well.after (.inl hx)).1 a
      have np := hp.disjoint x a
      simp [eq,ab.1,ab.2,a,np,nq] at D ⊢
      all_goals simp_all
    | by_cases b : x∈dst p
      · have eq := execute_dst A p hp b
        have ab := D.mp (.inl b)
        have nq : x∉dst q := fun hx => (h.well.after (.inr hx)).2 b
        simp [eq,ab.1,ab.2,a,b,nq] at S ⊢
        all_goals simp_all
      · rw [execute_unchanged A p a b]
        simp only [src,dst] at *
        simp_all

theorem Delta.mid_valid {q} (h : Delta A B (p++q))
    (va : ValidHoles T.cutTree A) (vb : ValidHoles T.cutTree B) :
    ValidHoles T.cutTree (execute A p) := by
  intro x hx
  cases ha : A x with
  | true => exact va x ha
  | false =>
    have hd := (h.factor.1.targets x).mpr ⟨ha,hx⟩
    exact vb x ((h.targets x).mp (by simp [dst] at *; exact .inl hd)).2

theorem Delta.keep {x} (h : Delta A B p) (ha : A x=true) (hb : B x=true)
    {q} (sub : q.Sublist p) : execute A q x=true := by
  have ns : x∉src p := by simp [h.sources,hb]
  have nd : x∉dst p := by simp [h.targets,ha]
  exact (execute_unchanged A q (fun hx => ns ((sub.map Prod.fst).subset hx))
    (fun hx => nd ((sub.map Prod.snd).subset hx))).trans ha

theorem split_pairs (p : PairList Nat) (P : Pair → Prop) :
    ∃ a b : PairList Nat, p.Perm (a++b) ∧ (∀ e∈a, P e) ∧ (∀ e∈b, ¬P e) := by
  classical
  obtain ⟨a,b,c,h,ha,hb,hc⟩ := partition3 (fun e => if P e then 0 else 1) p
  refine ⟨a,b++c,by simpa using h,?_,?_⟩
  · intro e he
    by_cases f : P e
    · exact f
    · simpa [f] using ha e he
  · intro e he f
    rcases List.mem_append.mp he with g|g
    · simpa [f] using hb e g
    · simpa [f] using hc e g

#print axioms entry_delta
#print axioms Delta.factor
#print axioms Delta.run
end P2775Temporal
