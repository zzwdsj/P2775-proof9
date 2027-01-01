import ConcreteReorder

namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace

theorem simple_exchange_composition (a : Holes) {x v y : Nat}
    (hxv : x≠v) (hxy : x≠y) (hvy : v≠y) (empty : a v=false) :
    shift (shift a (x,v)) (v,y)=shift a (x,y) := by
  funext z
  by_cases h1 : z=x <;> by_cases h2 : z=v <;> by_cases h3 : z=y <;>
    simp_all [shift]

theorem reverse_exchange_composition (a : Holes) {x v y : Nat}
    (hxv : x≠v) (hxy : x≠y) (hvy : v≠y) (empty : a v=true) :
    shift (shift a (v,y)) (x,v)=shift a (x,y) := by
  funext z
  by_cases h1 : z=x <;> by_cases h2 : z=v <;> by_cases h3 : z=y <;>
    simp_all [shift]

theorem one_slide {T : CutTree} {r a x y}
    (h : T.edge x y) (hx : x≠r) (hy : y≠r)
    (h1 : a x=true) (h2 : a y=false) :
    Primitive T 1 [] ⟨r,a⟩ ⟨r,shift a (x,y)⟩ := by
  have hh : Primitive T (T.distance x y+0) [] ⟨r,a⟩ ⟨r,shift a (x,y)⟩ :=
    .exchange (e:=(x,y)) (CutTree.edge_ne h) hx hy h1 h2 h (.nil _)
  have hd : T.distance x y=1 := h.2.2
  rw [hd] at hh
  exact hh

-- An endpoint exchange along a simple robot-avoiding path is exactly
-- as cheap as its length. Each individual move is a legal unit slide.
-- The proof recursively handles whether the next vertex is occupied.
-- The actual theorem is stated with the trace list type explicitly.
theorem endpoint_exchange_real {T : CutTree} {x y : Nat} {l : List Nat}
    (path : Walk T.edge x l y) (nd : (x::l).Nodup) (r : Nat)
    (outside : r∉x::l) :
    ∀ a : Holes, a x=true → a y=false →
      Primitive T l.length [] ⟨r,a⟩ ⟨r,shift a (x,y)⟩ := by
  induction path with
  | nil x =>
    intro a hx hy
    rw [hx] at hy; contradiction
  | @cons x v l y edge tail ih =>
    intro a hx hy
    have hxv : x≠v := CutTree.edge_ne edge
    have hnd := List.nodup_cons.mp nd
    have hxr : x≠r := fun eq=>outside (by simp [eq])
    have hvr : v≠r := fun eq=>outside (by simp [eq])
    have outside' : r∉v::l := fun h=>outside (List.mem_cons.mpr (.inr h))
    have hxy : x≠y := fun eq=>hnd.1 (eq.symm ▸ tail.end_mem)
    by_cases hvy : v=y
    · subst y
      -- A simple path cannot return to v: its suffix must be empty.
      have eq : l.length=0 := by
        have hg := simple_is_geodesic tail hnd.2
        rw [dist_diag] at hg; omega
      have hl : l=[] := List.length_eq_zero_iff.mp eq
      subst l
      simpa using one_slide edge hxr hvr hx hy
    · cases hav : a v with
      | false =>
        have p := one_slide edge hxr hvr hx hav
        have q := ih hnd.2 outside' (shift a (x,v))
          (by simp [shift,Ne.symm hxv])
          (by simp [shift,Ne.symm hxy,Ne.symm hvy,hy])
        have hh := p.append q
        rw [simple_exchange_composition a hxv hxy hvy hav] at hh
        simpa [Nat.add_comm] using hh
      | true =>
        have p := ih hnd.2 outside' a hav hy
        have q := one_slide edge hxr hvr
          (a:=shift a (v,y)) (by simp [shift,hxv,hxy,hx]) (by simp [shift])
        have hh := p.append q
        rw [reverse_exchange_composition a hxv hxy hvy hav] at hh
        simpa using hh

-- CutTree connectivity is a plain structural requirement: every two
-- valid vertices have a simple original graph path. Such paths are
-- automatically geodesic by simple_is_geodesic.
def Connected (T : CutTree) : Prop :=
  ∀ x y, T.valid x → T.valid y →
    ∃ l, Walk T.edge x l y ∧ (x::l).Nodup

theorem walk_split_at {adj : Nat→Nat→Prop} {x y : Nat} {l : List Nat}
    (h : Walk adj x l y) {r : Nat} (hr : r∈x::l) :
    ∃ p q, l=p++q ∧ Walk adj x p r ∧ Walk adj r q y ∧
        (x::p).Sublist (x::l) ∧ (r::q).Sublist (x::l) := by
  induction h with
  | nil x =>
    have eq : r=x := by simpa using hr
    subst r
    exact ⟨[],[],rfl,.nil _,.nil _,List.Sublist.refl _,List.Sublist.refl _⟩
  | @cons x v l y edge tail ih =>
    rcases List.mem_cons.mp hr with he|he
    · subst r
      exact ⟨[],v::l,rfl,.nil _,.cons edge tail,by simp,List.Sublist.refl _⟩
    · rcases ih he with ⟨p,q,eq,hp,hq,hps,hqs⟩
      exact ⟨v::p,q,by simp [eq],.cons edge hp,hq,.cons₂ _ hps,.cons _ hqs⟩

theorem avoid_means_path_outside {T : CutTree} {x y r} {l : List Nat}
    (h : Walk T.edge x l y) (nd : (x::l).Nodup)
    (hav : T.avoid r x y) : r∉x::l := by
  intro hr
  rcases walk_split_at h hr with ⟨p,q,eq,hp,hq,hps,hqs⟩
  have h1 := simple_is_geodesic hp (hps.nodup nd)
  have h2 := simple_is_geodesic hq (hqs.nodup nd)
  have h3 := simple_is_geodesic h nd
  rw [eq,List.length_append] at h3
  change dist T.cuts x y<dist T.cuts x r+dist T.cuts r y at hav
  omega

theorem macro_exchange_real {T : CutTree} (conn : Connected T) {r a x y}
    (validX : T.valid x) (validY : T.valid y)
    (hav : T.avoid r x y) (hx : a x=true) (hy : a y=false) :
    Primitive T (T.distance x y) [] ⟨r,a⟩ ⟨r,shift a (x,y)⟩ := by
  rcases conn x y validX validY with ⟨l,h,nd⟩
  rw [show T.distance x y=l.length from simple_is_geodesic h nd]
  exact endpoint_exchange_real h nd r (avoid_means_path_outside h nd hav) a hx hy

#print axioms endpoint_exchange_real
#print axioms macro_exchange_real

-- A macro planner may use an abstract Nat index. In the construction
-- all real holes start at valid vertices. Penalize crossing between
-- valid and invalid indices by more than the entire candidate budget.
-- This forces every affordable macro to use genuine vertices, without
-- adding artificial feasibility premises to the geometry lemmas.
def ValidHoles (T : CutTree) (a : Holes) : Prop :=
    ∀ x, a x=true → T.valid x

theorem valid_after_shift {T : CutTree} {a : Holes} {x y}
    (h : ValidHoles T a) (hy : T.valid y) :
    ValidHoles T (shift a (x,y)) := by
  intro z hz
  by_cases h1 : z=x
  · simp [shift,h1] at hz
  · by_cases h2 : z=y
    · exact h2.symm ▸ hy
    · exact h z (by simpa [shift,h1,h2] using hz)

theorem guarded_macro_real {T : CutTree} (conn : Connected T)
    (color : Nat→Nat) (validColor : ∀ x, color x=0 ↔ T.valid x)
    (budget : Nat) {o l s t}
    (h : Trace (P2775Blocked.penalized T.distance color (budget+1))
      T.avoid T.edge o l s t)
    (hvalid : ValidHoles T s.holes) (ho : o≤budget) :
    Primitive T o l s t := by
  induction h with
  | nil w => exact .nil _
  | @exchange r a e o l w hne h1 h2 hu hv hav tail ih =>
    have hx : T.valid e.1 := hvalid _ hu
    have cx := (validColor e.1).2 hx
    have hy : T.valid e.2 := by
      apply (validColor e.2).1
      by_cases hc : color e.2=0
      · exact hc
      · unfold P2775Blocked.penalized at ho
        rw [cx,if_neg (Ne.symm hc)] at ho
        omega
    have cy := (validColor e.2).2 hy
    have heq : P2775Blocked.penalized T.distance color (budget+1) e.1 e.2 =
        T.distance e.1 e.2 := by simp [P2775Blocked.penalized,cx,cy]
    rw [heq] at ho ⊢
    have hp := macro_exchange_real conn hx hy hav hu hv
    have hq := ih (valid_after_shift hvalid hy) (by omega)
    simpa using hp.append hq
  | robot hedge h1 h2 tail ih =>
    exact .robot hedge h1 h2 (ih hvalid ho)

-- Conversely the genuine unit slides are legal macro actions with
-- the original (unpenalized) metric and with the guarded metric.
theorem primitive_as_macro {T : CutTree} {o l s t}
    (h : Primitive T o l s t) (hr : T.valid s.robot) :
    Trace T.distance T.avoid T.edge o l s t := by
  induction h with
  | nil w => exact .nil _
  | exchange hne h1 h2 hu hv he tail ih =>
    exact .exchange hne h1 h2 hu hv (CutTree.edge_avoid he hr h1 h2) (ih hr)
  | robot edge h1 h2 tail ih => exact .robot edge h1 h2 (ih edge.2.1)

theorem primitive_as_guarded {T : CutTree} (color : Nat→Nat) (validColor : ∀ x, color x=0↔T.valid x)
    (budget : Nat) {o l s t} (h : Primitive T o l s t) (hr : T.valid s.robot) :
    Trace (P2775Blocked.penalized T.distance color (budget+1)) T.avoid T.edge o l s t := by
  induction h with
  | nil w => exact .nil _
  | @exchange r a e o l w hne h1 h2 hu hv he tail ih =>
    have hcolx := (validColor e.1).2 he.1
    have hcoly := (validColor e.2).2 he.2.1
    have hh := Trace.exchange (d:=P2775Blocked.penalized T.distance color (budget+1))
      (e:=e) hne h1 h2 hu hv (CutTree.edge_avoid he hr h1 h2) (ih hr)
    simpa [P2775Blocked.penalized,hcolx,hcoly] using hh
  | robot edge h1 h2 tail ih => exact .robot edge h1 h2 (ih edge.2.1)

#print axioms guarded_macro_real
#print axioms primitive_as_guarded

-- No optimality is lost when passing from actual moves to guarded
-- endpoint macros. An improving macro plan fits within the old total
-- step budget and can therefore be realized as actual unit slides.
theorem optimal_primitive_is_guarded {T : CutTree} (conn : Connected T)
    (color : Nat→Nat) (validColor : ∀ x, color x=0 ↔ T.valid x)
    {s : World} {target o l} (hv : ValidHoles T s.holes)
    (opt : P2775Global.Optimal T.distance (fun _ x y=>T.edge x y) T.edge s target o l) :
    P2775Global.Optimal (P2775Blocked.penalized T.distance color (o+l.length+1))
      T.avoid T.edge s target o l := by
  intro t p m goal alt
  by_cases hbudget : p+m.length≤o+l.length
  · have hp : p≤o+l.length := by omega
    exact opt t p m goal (guarded_macro_real conn color validColor (o+l.length) alt hv hp)
  · exact ⟨by omega,fun he=>False.elim (hbudget (by omega))⟩

#print axioms optimal_primitive_is_guarded
end P2775Concrete
