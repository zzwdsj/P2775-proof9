import BridgeTrace

namespace P2775Blocked
open P2775Matching P2775Staged P2775Local P2775Actual P2775Trace

variable {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}

-- Assign an artificial cost L to crossing between regions. The metric
-- still satisfies the triangle inequality, and any matching of cost
-- below L must remain within each region. This avoids duplicating the
-- matching composition/pruning proof with a region-color invariant.
def penalized (d : Nat→Nat→Nat) (color : Nat→Nat) (L : Nat) (x y : Nat) : Nat :=
  d x y + (if color x=color y then 0 else L)

theorem penalized_diag (d : Nat→Nat→Nat) (diag : ∀ x, d x x=0)
    (color : Nat→Nat) (L : Nat) : ∀ x, penalized d color L x x=0 := by
  intro x; simp [penalized,diag]

theorem penalized_triangle (d : Nat→Nat→Nat)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (color : Nat→Nat) (L : Nat) :
    ∀ a b c, penalized d color L a c≤penalized d color L a b+penalized d color L b c := by
  intro a b c
  have ht := triangle a b c
  unfold penalized
  by_cases h : color a=color c
  · simp [h]; omega
  · by_cases hab : color a=color b
    · have hbc : color b≠color c := fun he=>h (hab.trans he)
      simp [h,hab,hbc]; omega
    · by_cases hbc : color b=color c <;> simp [h,hab,hbc] <;> omega

theorem recost {d' : Nat→Nat→Nat} {avoid' : Nat→Nat→Nat→Prop}
    (eq : ∀ r x y, avoid r x y → d x y=d' x y)
    (valid : ∀ r x y, avoid r x y → avoid' r x y)
    {o l s t} (h : Trace d avoid adj o l s t) :
    Trace d' avoid' adj o l s t := by
  induction h with
  | nil w => exact .nil _
  | @exchange r a e o l w h0 h1 h2 h3 h4 h5 tail ih =>
    rw [eq r e.1 e.2 h5]
    exact .exchange h0 h1 h2 h3 h4 (valid r e.1 e.2 h5) ih
  | robot h0 h1 h2 tail ih => exact .robot h0 h1 h2 ih

theorem cost_pair_le (d : Nat→Nat→Nat) (p : PairList Nat) (e : Nat×Nat)
    (he : e∈p) : d e.1 e.2≤cost d p := by
  induction p with
  | nil => contradiction
  | cons x p ih =>
    rcases List.mem_cons.mp he with rfl|he'
    · rcases e; simp [cost]
    · rcases x; have := ih he'; simp [cost]; omega

theorem cost_original_le (d : Nat→Nat→Nat) (color : Nat→Nat) (L : Nat) (p : PairList Nat) :
    cost d p≤cost (penalized d color L) p := by
  induction p with
  | nil => simp [cost]
  | cons e p ih =>
    rcases e with ⟨x,y⟩
    simp only [cost,penalized]; omega

-- A stationary transport whose actual moves all stay within specified
-- regions can be replayed at a different robot vertex v if v is common
-- vacant and any two other vertices in the same region can exchange
-- while avoiding v. This is precisely the no-side-neighbour case
-- after choosing the regions as the components at v (with v assigned
-- to the incoming component).
theorem replay_by_regions
    (diag : ∀ x, d x x=0) (triangle : ∀ a b c, d a c≤d a b+d b c)
    (color : Nat→Nat) (r v : Nat) (a b : Holes) (o : Nat)
    (old : Trace d (fun r x y => avoid r x y ∧ color x=color y) adj o [] ⟨r,a⟩ ⟨r,b⟩)
    (ha : a v=true) (hb : b v=true)
    (A : List Nat) (nd : A.Nodup) (aset : holeSet A=a)
    (safe : ∀ x y, x≠v → y≠v → color x=color y → avoid v x y) :
    ∃ k, Trace d avoid adj k [] ⟨v,a⟩ ⟨v,b⟩ ∧ k≤o := by
  let d' := penalized d color (o+1)
  have old' : Trace d' avoid adj o [] ⟨r,a⟩ ⟨r,b⟩ :=
    recost (by intro r x y h; simp [d',penalized,h.2]) (by intro r x y h; exact h.1) old
  rcases matching_of_plan (penalized_diag d diag color (o+1))
    (penalized_triangle d triangle color (o+1)) old'.counted A nd aset with
    ⟨B,p,hB,bset,hps,hpt,hcost⟩
  rcases prune_common d' (penalized_diag d diag color (o+1))
    (penalized_triangle d triangle color (o+1)) p
    (hps.nodup_iff.mpr nd) (hpt.nodup_iff.mpr hB) with ⟨q,hq1,hq2,hs,ht,hqc⟩
  have ds : ∀ x, x∈src q ↔ a x=true ∧ b x=false := by
    intro x; rw [hs x,hps.mem_iff,hpt.mem_iff,←holeSet_true A x,←holeSet_false B x,aset,bset]
  have dt : ∀ x, x∈dst q ↔ a x=false ∧ b x=true := by
    intro x; rw [ht x,hps.mem_iff,hpt.mem_iff,←holeSet_false A x,←holeSet_true B x,aset,bset]
    exact and_comm
  have well : Well q := by
    refine ⟨hq1,hq2,?_⟩
    intro x hx hy
    have f := ((ds x).mp hx).1
    have g := ((dt x).mp hy).1
    rw [f] at g; contradiction
  have ready : Ready a q := by
    intro e he; exact ⟨((ds e.1).mp (List.mem_map.mpr ⟨e,he,rfl⟩)).1,
      ((dt e.2).mp (List.mem_map.mpr ⟨e,he,rfl⟩)).1⟩
  have hsafe : Safe v q avoid := by
    intro e he
    have hf := ((ds e.1).mp (List.mem_map.mpr ⟨e,he,rfl⟩)).2
    have hg := ((dt e.2).mp (List.mem_map.mpr ⟨e,he,rfl⟩)).1
    have e1 : e.1≠v := by intro eq; rw [eq,hb] at hf; contradiction
    have e2 : e.2≠v := by intro eq; rw [eq,ha] at hg; contradiction
    have color_eq : color e.1=color e.2 := by
      by_cases hne : color e.1=color e.2
      · exact hne
      · have h := cost_pair_le d' q e he
        simp [d',penalized,hne] at h
        change d e.1 e.2+(o+1)≤cost d' q at h
        change cost d' p≤o at hcost
        omega
    exact ⟨e1,e2,safe _ _ e1 e2 color_eq⟩
  have h := execute_trace (d:=d) (adj:=adj) v a q well ready hsafe
  rw [exact_effect a b q well ds dt] at h
  have hle := cost_original_le d color (o+1) q
  change cost d' p≤o at hcost
  change cost d q≤cost d' q at hle
  exact ⟨_,h,by omega⟩

#print axioms replay_by_regions

-- Original normalized trace s,v,q,v,s has two straight journeys and
-- all relevant exchanges at q. If the side branches never admit a
-- crossing, color can assign v to the s component and distinguish
-- every other component. Then the q excursion is removable.
theorem blocked_detour_replace
    (diag : ∀ x, d x x=0) (triangle : ∀ a b c, d a c≤d a b+d b c)
    (color : Nat→Nat) (s v q : Nat) (a b : Holes) (o : Nat)
    (old : Trace d (fun r x y => avoid r x y ∧ color x=color y) adj o [] ⟨q,a⟩ ⟨q,b⟩)
    (entS : a s=true) (entV : a v=true)
    (exitS : b s=true) (exitV : b v=true)
    (sv : adj s v) (vs : adj v s)
    (A : List Nat) (nd : A.Nodup) (aset : holeSet A=a)
    (safe : ∀ x y, x≠v → y≠v → color x=color y → avoid v x y) :
    ∃ k, Trace d avoid adj k [v,s] ⟨s,a⟩ ⟨s,b⟩ ∧ k≤o := by
  rcases replay_by_regions diag triangle color q v a b o old entV exitV A nd aset safe with
    ⟨k,hm,hk⟩
  have p : Trace d avoid adj 0 [v] ⟨s,a⟩ ⟨v,a⟩ := .robot sv entS entV (.nil _)
  have q' : Trace d avoid adj 0 [s] ⟨v,b⟩ ⟨s,b⟩ := .robot vs exitV exitS (.nil _)
  exact ⟨k,by simpa using (p.append hm).append q',hk⟩

#print axioms blocked_detour_replace

-- At a fixed robot vertex, individual unit slides (not opaque macro
-- exchanges) record that specified side roots never become vacant.
def Blocked (ban : Nat→Prop) (a : Holes) : Prop := ∀ x, ban x → a x=false

inductive StationarySlides (d : Nat→Nat→Nat) (adj : Nat→Nat→Prop)
    (r : Nat) (ban : Nat→Prop) : Nat→Holes→Holes→Prop where
  | nil {a} : Blocked ban a → StationarySlides d adj r ban 0 a a
  | slide {a b x y o} :
      adj x y → x≠y → x≠r → y≠r → a x=true → a y=false →
      Blocked ban a → Blocked ban (shift a (x,y)) →
      StationarySlides d adj r ban o (shift a (x,y)) b →
      StationarySlides d adj r ban (d x y+o) a b

-- If an elementary edge changes region, it is incident either to a
-- perpetually blocked side root or the current robot vertex. Moving
-- along it is impossible: a source is free beforehand and a destination
-- is free afterward. This discharges the color premise of the preceding
-- transport lemma without assuming that macros expose their internals.
theorem blocked_slides_color
    (color : Nat→Nat) (r : Nat) (ban : Nat→Prop)
    (edgeAvoid : ∀ x y, adj x y → x≠r → y≠r → avoid r x y)
    (crossing : ∀ x y, adj x y → color x≠color y →
      ban x ∨ ban y ∨ x=r ∨ y=r)
    {o a b} (h : StationarySlides d adj r ban o a b) :
    Trace d (fun r x y=>avoid r x y ∧ color x=color y) adj o [] ⟨r,a⟩ ⟨r,b⟩ := by
  induction h with
  | nil hb => exact .nil _
  | @slide a b x y o hedge hne hx hy h1 h2 hb hb' tail ih =>
    have hh : color x=color y := by
      by_cases he : color x=color y
      · exact he
      · rcases crossing x y hedge he with h|h|h|h
        · have hf := hb x h; rw [h1] at hf; contradiction
        · have hf := hb' y h
          simp [shift,Ne.symm hne] at hf
        · exact False.elim (hx h)
        · exact False.elim (hy h)
    exact .exchange (e:=(x,y)) hne hx hy h1 h2 ⟨edgeAvoid _ _ hedge hx hy,hh⟩ ih

theorem blocked_primitive_detour_replace
    (diag : ∀ x, d x x=0) (triangle : ∀ a b c, d a c≤d a b+d b c)
    (color : Nat→Nat) (s v q : Nat) (ban : Nat→Prop) (a b : Holes) (o : Nat)
    (old : StationarySlides d adj q ban o a b)
    (edgeAvoid : ∀ x y, adj x y → x≠q → y≠q → avoid q x y)
    (crossing : ∀ x y, adj x y → color x≠color y → ban x ∨ ban y ∨ x=q ∨ y=q)
    (entS : a s=true) (entV : a v=true)
    (exitS : b s=true) (exitV : b v=true)
    (sv : adj s v) (vs : adj v s)
    (A : List Nat) (nd : A.Nodup) (aset : holeSet A=a)
    (safe : ∀ x y, x≠v → y≠v → color x=color y → avoid v x y) :
    ∃ k, Trace d avoid adj k [v,s] ⟨s,a⟩ ⟨s,b⟩ ∧ k≤o :=
  blocked_detour_replace diag triangle color s v q a b o
    (blocked_slides_color color q ban edgeAvoid crossing old)
    entS entV exitS exitV sv vs A nd aset safe

#print axioms blocked_slides_color
#print axioms blocked_primitive_detour_replace
end P2775Blocked
