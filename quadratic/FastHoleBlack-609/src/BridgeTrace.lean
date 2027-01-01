import GlobalNormalization

namespace P2775BridgeTrace
open P2775Staged P2775Trace P2775Global

abbrev Side := Nat→Bool

def mask (L : Side) (s : Bool) (a : Holes) : Holes :=
  fun x => if L x=s then a x else false

def merge (L : Side) (a b : Holes) : Holes :=
  fun x => if L x then a x else b x

theorem merge_mask (L : Side) (a : Holes) :
    merge L (mask L true a) (mask L false a)=a := by
  funext x; cases h : L x <;> simp [merge,mask,h]

theorem mask_shift_same (L : Side) (s : Bool) (a : Holes) (e : Nat×Nat)
    (h1 : L e.1=s) (h2 : L e.2=s) :
    mask L s (shift a e)=shift (mask L s a) e := by
  funext x; by_cases h : x=e.1
  · subst x; simp [mask,shift,h1]
  · by_cases h' : x=e.2
    · subst x; simp [mask,shift,h,h2]
    · simp [mask,shift,h,h']

theorem mask_shift_other (L : Side) (s : Bool) (a : Holes) (e : Nat×Nat)
    (h1 : L e.1≠s) (h2 : L e.2≠s) :
    mask L s (shift a e)=mask L s a := by
  funext x; by_cases h : x=e.1
  · subst x; simp [mask,shift,h1]
  · by_cases h' : x=e.2
    · subst x; simp [mask,shift,h,h2]
    · simp [mask,shift,h,h']

variable {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}

-- Project all obstacle movements to each half of a fixed cut edge.
-- Unlike counting number of exchanges, the index is actual tree distance.
inductive Chain (d : Nat→Nat→Nat) (L : Side) (s : Bool) : Nat→Holes→Holes→Prop where
  | nil (a) : Chain d L s 0 a a
  | cons {a b e c} :
      e.1≠e.2 → L e.1=s → L e.2=s → a e.1=true → a e.2=false →
      Chain d L s c (shift a e) b → Chain d L s (d e.1 e.2+c) a b

structure Cut (L : Side) (a b : Nat) (avoid : Nat→Nat→Nat→Prop) : Prop where
  aLeft : L a=true
  bRight : L b=false
  within : ∀ r x y, r=a ∨ r=b → avoid r x y → L x=L y
  fromA : ∀ x y, L x=false → L y=false → avoid a x y
  fromB : ∀ x y, L x=true → L y=true → avoid b x y

theorem project {L a b} (cut : Cut L a b avoid) {o l q t}
    (plan : Trace d avoid adj o l q t)
    (positions : ∀ x∈q.robot::l, x=a ∨ x=b) :
    ∃ i j, i+j=o ∧
      Chain d L true i (mask L true q.holes) (mask L true t.holes) ∧
      Chain d L false j (mask L false q.holes) (mask L false t.holes) := by
  induction plan with
  | nil w => exact ⟨0,0,rfl,.nil _,.nil _⟩
  | @exchange r occ e o l w hne h1 h2 h3 h4 h5 tail ih =>
    have same := cut.within r e.1 e.2 (positions r (by simp)) h5
    rcases ih positions with ⟨i,j,hs,hl,hr⟩
    cases hside : L e.1 with
    | false =>
      have hother : L e.2=false := same.symm.trans hside
      rw [mask_shift_other L true occ e (by simp [hside]) (by simp [hother])] at hl
      rw [mask_shift_same L false occ e hside hother] at hr
      have hc := Chain.cons (d:=d) hne hside hother (by simp [mask,hside,h3]) (by simp [mask,hother,h4]) hr
      exact ⟨i,d e.1 e.2+j,by omega,hl,hc⟩
    | true =>
      have hother : L e.2=true := same.symm.trans hside
      rw [mask_shift_other L false occ e (by simp [hside]) (by simp [hother])] at hr
      rw [mask_shift_same L true occ e hside hother] at hl
      have hc := Chain.cons (d:=d) hne hside hother (by simp [mask,hside,h3]) (by simp [mask,hother,h4]) hl
      exact ⟨d e.1 e.2+i,j,by omega,hc,hr⟩
  | @robot r v occ o l w hedge h1 h2 tail ih =>
    exact ih (fun x hx=>positions x (by simp [hx]))

theorem merge_shift_left (L : Side) (a b : Holes) (e : Nat×Nat)
    (h1 : L e.1=true) (h2 : L e.2=true) :
    merge L (shift a e) b=shift (merge L a b) e := by
  funext x; by_cases h : x=e.1
  · subst x; simp [merge,shift,h1]
  · by_cases h' : x=e.2
    · subst x; simp [merge,shift,h,h2]
    · simp [merge,shift,h,h']

theorem merge_shift_right (L : Side) (a b : Holes) (e : Nat×Nat)
    (h1 : L e.1=false) (h2 : L e.2=false) :
    merge L a (shift b e)=shift (merge L a b) e := by
  funext x; by_cases h : x=e.1
  · subst x; simp [merge,shift,h1]
  · by_cases h' : x=e.2
    · subst x; simp [merge,shift,h,h2]
    · simp [merge,shift,h,h']

theorem replay_left {L a b} (cut : Cut L a b avoid) {o p q}
    (h : Chain d L true o p q) (r : Holes) :
    Trace d avoid adj o [] ⟨b,merge L p r⟩ ⟨b,merge L q r⟩ := by
  induction h with
  | nil p => exact .nil _
  | @cons p q e c hne h1 h2 h3 h4 tail ih =>
    have h1' : e.1≠b := by intro eq; rw [eq,cut.bRight] at h1; contradiction
    have h2' : e.2≠b := by intro eq; rw [eq,cut.bRight] at h2; contradiction
    rw [merge_shift_left L p r e h1 h2] at ih
    exact .exchange hne h1' h2' (by simp [merge,h1,h3]) (by simp [merge,h2,h4]) (cut.fromB _ _ h1 h2) ih

theorem replay_right {L a b} (cut : Cut L a b avoid) {o p q}
    (h : Chain d L false o p q) (r : Holes) :
    Trace d avoid adj o [] ⟨a,merge L r p⟩ ⟨a,merge L r q⟩ := by
  induction h with
  | nil p => exact .nil _
  | @cons p q e c hne h1 h2 h3 h4 tail ih =>
    have h1' : e.1≠a := by intro eq; rw [eq,cut.aLeft] at h1; contradiction
    have h2' : e.2≠a := by intro eq; rw [eq,cut.aLeft] at h2; contradiction
    rw [merge_shift_right L r p e h1 h2] at ih
    exact .exchange hne h1' h2' (by simp [merge,h1,h3]) (by simp [merge,h2,h4]) (cut.fromA _ _ h1 h2) ih

-- Triple crossing a,b,a,b is never needed; same actual obstacle cost,
-- identical start/end boards, and precisely two fewer robot steps.
theorem triple_replace {L a b} (cut : Cut L a b avoid) (edge : adj a b)
    {o h k} (old : Trace d avoid adj o [b,a,b] ⟨a,h⟩ ⟨b,k⟩)
    (ha : h a=true) (hb : k b=true) :
    Trace d avoid adj o [b] ⟨a,h⟩ ⟨b,k⟩ := by
  rcases project cut old (by intro x hx; simp at hx; rcases hx with h|h|h|h <;> simp [h]) with
    ⟨i,j,hs,hl,hr⟩
  let m := merge L (mask L true h) (mask L false k)
  have left : m a=true := by simp [m,merge,mask,cut.aLeft,ha]
  have right : m b=true := by simp [m,merge,mask,cut.bRight,hb]
  have p := replay_right (adj:=adj) cut hr (mask L true h)
  have q : Trace d avoid adj 0 [b] ⟨a,m⟩ ⟨b,m⟩ := .robot edge left right (.nil _)
  have r := replay_left (adj:=adj) cut hl (mask L false k)
  change Trace d avoid adj j [] ⟨a,merge L (mask L true h) (mask L false h)⟩ ⟨a,m⟩ at p
  change Trace d avoid adj i [] ⟨b,m⟩ ⟨b,merge L (mask L true k) (mask L false k)⟩ at r
  rw [merge_mask] at p r
  have hh := (p.append q).append r
  have eq : j+0+i=o := by omega
  rw [eq] at hh
  simpa using hh

#print axioms triple_replace

theorem start_free {o l s t} (h : Trace d avoid adj o l s t) (hne : l≠[]) :
    s.holes s.robot=true := by
  induction h with
  | nil w => contradiction
  | @exchange r a e o l w h0 h1 h2 h3 h4 h5 tail ih =>
    have hi := ih hne
    simpa [shift,Ne.symm h1,Ne.symm h2] using hi
  | robot h0 h1 h2 tail ih => exact h1

theorem end_free {o l s t} (h : Trace d avoid adj o l s t) (free : s.holes s.robot=true) :
    t.holes t.robot=true := by
  induction h with
  | nil w => exact free
  | @exchange r a e o l w h0 h1 h2 h3 h4 h5 tail ih =>
    exact ih (by simpa [shift,Ne.symm h1,Ne.symm h2] using free)
  | robot h0 h1 h2 tail ih => exact ih h2

theorem no_initial_triple {L a b}
    (cut : Cut L a b avoid) (edge : adj a b)
    {o l h t} (old : Trace d avoid adj o ([b,a,b]++l) ⟨a,h⟩ t)
    (opt : Optimal d avoid adj ⟨a,h⟩ t.robot o ([b,a,b]++l)) : False := by
  rcases old.split with ⟨q,i,j,hs,hp,hq⟩
  have hmem := (trace_walk hp).end_mem
  have he : q.robot=b := by
    -- A trace's endpoint is its last destination, not any visited point.
    have w := trace_walk hp
    cases q with
    | mk r k =>
      change Walk adj a [b,a,b] r at w
      cases w with
      | cons e1 w =>
        cases w with
        | cons e2 w =>
          cases w with
          | cons e3 w =>
            cases w
            rfl
  cases q with
  | mk r k =>
    change r=b at he
    subst r
    have ha := start_free hp (by simp)
    have hb := end_free hp ha
    have hp' := triple_replace cut edge hp ha hb
    have hh := opt t (i+j) ([b]++l) rfl (hp'.append hq)
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega

#print axioms no_initial_triple

open P2775Grammar

-- Assemble the now fully proved triple exclusion with the structural
-- induction. The remaining two obligations concern extracting the
-- entrance/exit boards (and, in the same-child case, the blocked
-- primitive detour) from a real tree trajectory.
def ExcludeOther (par : Nat→Nat) (target : Nat) : Prop :=
  ∀ (w t : World) (o v x : Nat) (e k l probe : List Nat),
    t.robot=target → Child par target v x → x≠w.robot →
    (probe=[] ∨ probe=[par v,v]) →
    Excursion par target v x e → Park par target v x k →
    Continue par target v (par v) l →
    (e≠[x,v] ∨ k≠[] ∨ probe≠[]) →
    Trace d avoid adj o ([v]++probe++e++k++[par v]++l) w t →
    Optimal d avoid adj w target o ([v]++probe++e++k++[par v]++l) → False

def ExcludeSame (par : Nat→Nat) (target : Nat) : Prop :=
  ∀ (w t : World) (o v : Nat) (e k l : List Nat),
    t.robot=target → Excursion par target v w.robot e →
    Park par target v w.robot k → Continue par target v (par v) l →
    Trace d avoid adj o ([v,par v,v]++e++k++[par v]++l) w t →
    Optimal d avoid adj w target o ([v,par v,v]++e++k++[par v]++l) → False

theorem normalize_with_two_obligations
    (par : Nat→Nat) (target : Nat)
    (edges : ∀ a b, adj a b → Child par target a b ∨ Child par target b a)
    (cuts : ∀ a b, adj a b → ∃ L, Cut L a b avoid)
    (other : ExcludeOther (d:=d) (avoid:=avoid) (adj:=adj) par target)
    (same : ExcludeSame (d:=d) (avoid:=avoid) (adj:=adj) par target)
    {o l w t} (h : Trace d avoid adj o l w t)
    (goal : t.robot=target) (opt : Optimal d avoid adj w target o l) :
    Canonical par target w.robot l := by
  apply canonical_from_local_exclusions par target edges _ h goal opt
  intro w t o v l goal h opt bad
  generalize htraceeq : v::l = trace at h opt bad
  cases bad with
  | triple rest =>
    have hedge := (trace_first (show Trace d avoid adj o (v::(w.robot::v::rest)) w t from h)).1
    rcases cuts w.robot v hedge with ⟨L,cut⟩
    cases w with
    | mk a h0 =>
      exact no_initial_triple cut hedge h (by simpa [goal] using opt)
  | otherChild x e k l probe hx hne hp hex hk hc hn =>
    exact other w t o v x e k l probe goal hx hne hp hex hk hc hn h opt
  | sameChildProbe e k l hx hk hc =>
    exact same w t o v e k l goal hx hk hc h opt

#print axioms normalize_with_two_obligations
end P2775BridgeTrace
