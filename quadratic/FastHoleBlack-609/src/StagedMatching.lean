import MatchingReplacement
namespace P2775Staged
open P2775Matching
abbrev Pair := Nat × Nat
abbrev Holes := Nat → Bool

structure Well (p : PairList Nat) : Prop where
  sources : (src p).Nodup
  targets : (dst p).Nodup
  disjoint : ∀ x, x∈src p → x∉dst p

theorem Well.tail {e : Pair} {p} (h : Well (e::p)) : Well p := by
  refine ⟨(List.nodup_cons.mp h.sources).2,(List.nodup_cons.mp h.targets).2,?_⟩
  intro x hs ht
  exact h.disjoint x (List.mem_cons.mpr (.inr hs)) (List.mem_cons.mpr (.inr ht))

theorem Well.head {e : Pair} {p} (h : Well (e::p)) :
    e.1 ≠ e.2 ∧ e.1∉src p ∧ e.1∉dst p ∧ e.2∉src p ∧ e.2∉dst p := by
  have ha : e.1∈src (e::p) := by simp [src]
  have hb : e.2∈dst (e::p) := by simp [dst]
  refine ⟨?_,(List.nodup_cons.mp h.sources).1,?_,?_,(List.nodup_cons.mp h.targets).1⟩
  · intro eq
    exact h.disjoint e.1 ha (eq ▸ hb)
  · intro ht
    exact h.disjoint e.1 ha (List.mem_cons.mpr (.inr ht))
  · intro hs
    exact h.disjoint e.2 (List.mem_cons.mpr (.inr hs)) hb

theorem Well.of_perm {p q : PairList Nat} (h : Well p) (hp : p.Perm q) : Well q := by
  refine ⟨(hp.map Prod.fst).nodup_iff.mp h.sources,(hp.map Prod.snd).nodup_iff.mp h.targets,?_⟩
  intro x hs ht
  exact h.disjoint x ((hp.map Prod.fst).mem_iff.mpr hs) ((hp.map Prod.snd).mem_iff.mpr ht)

theorem Well.sub {p q : PairList Nat} (h : Well p) (hq : q.Sublist p) : Well q := by
  refine ⟨h.sources.sublist (hq.map Prod.fst),h.targets.sublist (hq.map Prod.snd),?_⟩
  intro x hs ht
  exact h.disjoint x (List.Sublist.subset (hq.map Prod.fst) hs) (List.Sublist.subset (hq.map Prod.snd) ht)

theorem nodup_cross {A : Type} {x : A} {p q : List A}
    (h : (p++q).Nodup) (hp : x∈p) (hq : x∈q) : False := by
  induction p with
  | nil => simp at hp
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp h
    rcases List.mem_cons.mp hp with heq | hm
    · subst y
      exact hnd.1 (List.mem_append.mpr (.inr hq))
    · exact ih hnd.2 hm

theorem Well.after {p q : PairList Nat} (h : Well (p++q)) {x : Nat}
    (hx : x∈src q ∨ x∈dst q) : x∉src p ∧ x∉dst p := by
  have hs : (src p++src q).Nodup := by simpa [src] using h.sources
  have ht : (dst p++dst q).Nodup := by simpa [dst] using h.targets
  rcases hx with hx | hx
  · constructor
    · intro hp; exact nodup_cross hs hp hx
    · intro hp
      exact h.disjoint x (by simp [src] at *; exact Or.inr hx)
        (by simp [dst] at *; exact Or.inl hp)
  · constructor
    · intro hp
      exact h.disjoint x (by simp [src] at *; exact Or.inl hp)
        (by simp [dst] at *; exact Or.inr hx)
    · intro hp; exact nodup_cross ht hp hx

def shift (a : Holes) (e : Pair) : Holes :=
  fun x => if x=e.1 then false else if x=e.2 then true else a x

def execute (a : Holes) : PairList Nat → Holes
  | [] => a
  | e::p => execute (shift a e) p

theorem execute_append (a : Holes) (p q : PairList Nat) :
    execute a (p++q)=execute (execute a p) q := by
  induction p generalizing a with
  | nil => rfl
  | cons e p ih => exact ih (shift a e)

theorem execute_unchanged (a : Holes) (p : PairList Nat) {x : Nat}
    (hs : x∉src p) (ht : x∉dst p) :
    execute a p x = a x := by
  induction p generalizing a with
  | nil => rfl
  | cons e p ih =>
    have h1 : x ≠ e.1 := fun h => hs (List.mem_cons.mpr (.inl h))
    have h2 : x ≠ e.2 := fun h => ht (List.mem_cons.mpr (.inl h))
    have hs' : x∉src p := fun h => hs (List.mem_cons.mpr (.inr h))
    have ht' : x∉dst p := fun h => ht (List.mem_cons.mpr (.inr h))
    change execute (shift a e) p x = a x
    rw [ih (shift a e) hs' ht']
    simp [shift,h1,h2]

theorem execute_src (a : Holes) (p : PairList Nat) (h : Well p) {x : Nat}
    (hx : x∈src p) : execute a p x=false := by
  induction p generalizing a with
  | nil => simp [src] at hx
  | cons e p ih =>
    rcases List.mem_cons.mp hx with he|he
    · subst x
      change execute (shift a e) p e.1=false
      rw [execute_unchanged _ _ h.head.2.1 h.head.2.2.1]
      simp [shift]
    · exact ih (shift a e) h.tail he

theorem execute_dst (a : Holes) (p : PairList Nat) (h : Well p) {x : Nat}
    (hx : x∈dst p) : execute a p x=true := by
  induction p generalizing a with
  | nil => simp [dst] at hx
  | cons e p ih =>
    rcases List.mem_cons.mp hx with he|he
    · subst x
      change execute (shift a e) p e.2=true
      rw [execute_unchanged _ _ h.head.2.2.2.1 h.head.2.2.2.2]
      simp [shift,Ne.symm h.head.1]
    · exact ih (shift a e) h.tail he

-- State that the endpoints of every pending pair have the required
-- initial occupancy. Since pairs are disjoint, this is enough.
def Ready (a : Holes) (p : PairList Nat) : Prop :=
  ∀ e∈p, a e.1=true ∧ a e.2=false

theorem ready_tail_after (a : Holes) (e : Pair) (p : PairList Nat)
    (h : Well (e::p)) (r : Ready a (e::p)) :
    Ready (shift a e) p := by
  intro x hx
  have ha := r x (List.mem_cons.mpr (.inr hx))
  have hs : x.1 ∈ src p := List.mem_map.mpr ⟨x,hx,rfl⟩
  have ht : x.2 ∈ dst p := List.mem_map.mpr ⟨x,hx,rfl⟩
  have a1 : x.1 ≠ e.1 := by intro eq; rw [eq] at hs; exact h.head.2.1 hs
  have a2 : x.1 ≠ e.2 := by intro eq; rw [eq] at hs; exact h.head.2.2.2.1 hs
  have b1 : x.2 ≠ e.1 := by intro eq; rw [eq] at ht; exact h.head.2.2.1 ht
  have b2 : x.2 ≠ e.2 := by intro eq; rw [eq] at ht; exact h.head.2.2.2.2 ht
  simpa [shift,a1,a2,b1,b2] using ha

theorem ready_after_prefix (a : Holes) (p q : PairList Nat)
    (h : Well (p++q)) (r : Ready a (p++q)) :
    Ready (execute a p) q := by
  intro e he
  have hr := r e (List.mem_append.mpr (.inr he))
  have hs := h.after (.inl (List.mem_map.mpr ⟨e,he,rfl⟩))
  have ht := h.after (.inr (List.mem_map.mpr ⟨e,he,rfl⟩))
  rw [execute_unchanged a p hs.1 hs.2,execute_unchanged a p ht.1 ht.2]
  exact hr

-- Endpoint macro-exchanges and individual robot moves.
structure World where
  robot : Nat
  holes : Holes

variable (d : Nat→Nat→Nat) (avoid : Nat→Nat→Nat→Prop) (adj : Nat→Nat→Prop)

inductive Plan : Nat → World → World → Prop where
  | nil (w) : Plan 0 w w
  | exchange {r a e k w} :
    e.1≠e.2 → e.1≠r → e.2≠r →
    a e.1=true → a e.2=false → avoid r e.1 e.2 →
    Plan k ⟨r,shift a e⟩ w →
    Plan (d e.1 e.2+k) ⟨r,a⟩ w
  | robot {r v a k w} :
    adj r v → a r=true → a v=true →
    Plan k ⟨v,a⟩ w → Plan (1+k) ⟨r,a⟩ w

variable {d avoid adj}

theorem Plan.append {i j s t u} (h : Plan d avoid adj i s t)
    (k : Plan d avoid adj j t u) : Plan d avoid adj (i+j) s u := by
  induction h generalizing j u with
  | nil w => simpa using k
  | @exchange r a e n w hne h1 h2 h3 h4 h5 tail ih =>
    have hh := Plan.exchange hne h1 h2 h3 h4 h5 (ih k)
    simpa only [Nat.add_assoc] using hh
  | @robot r v a n w h1 h2 h3 tail ih =>
    have hh := Plan.robot h1 h2 h3 (ih k)
    simpa only [Nat.add_assoc] using hh

def Safe (r : Nat) (p : PairList Nat) (avoid : Nat→Nat→Nat→Prop) : Prop :=
  ∀ e∈p, e.1≠r ∧ e.2≠r ∧ avoid r e.1 e.2

theorem execute_legal (r : Nat) (a : Holes) (p : PairList Nat)
    (h : Well p) (ready : Ready a p) (safe : Safe r p avoid) :
    Plan d avoid adj (cost d p) ⟨r,a⟩ ⟨r,execute a p⟩ := by
  induction p generalizing a with
  | nil => exact Plan.nil _
  | cons e p ih =>
    have he := ready e (by simp)
    have hs := safe e (by simp)
    have ht : Safe r p avoid := fun e' he' => safe e' (List.mem_cons.mpr (.inr he'))
    have htail := ih (shift a e) h.tail (ready_tail_after a e p h ready) ht
    rcases e with ⟨x,y⟩
    exact Plan.exchange h.head.1 hs.1 hs.2.1 he.1 he.2 hs.2.2 htail

theorem cost_append (d : Nat→Nat→Nat) (p q : PairList Nat) :
    cost d (p++q)=cost d p+cost d q := by
  induction p with
  | nil => simp [cost]
  | cons e p ih =>
    rcases e with ⟨a,b⟩
    simp [cost,ih, Nat.add_assoc]

-- Three phases for a replacement p0->v->z->v->q0.
-- Sources and destinations have already been made disjoint by fixing
-- common holes. Every pair has been assigned to a safe phase.
theorem staged_replacement
    (a : Holes) (early middle late : PairList Nat) (p0 v z q0 : Nat)
    (well : Well (early++middle++late))
    (ready : Ready a (early++middle++late))
    (safeE : Safe p0 early avoid) (safeM : Safe z middle avoid) (safeL : Safe q0 late avoid)
    (adj1 : adj p0 v) (adj2 : adj v z) (adj3 : adj z v) (adj4 : adj v q0)
    (entryP : a p0=true) (entryV : a v=true) (entryZ : a z=true)
    (fixedV : v∉src (early++middle++late) ∧ v∉dst (early++middle++late))
    (fixedZ : z∉src (early++middle++late) ∧ z∉dst (early++middle++late))
    (exitQ : execute a (early++middle++late) q0=true)
    (lateQ : q0∉src late ∧ q0∉dst late) :
    Plan d avoid adj (cost d (early++middle++late)+4)
      ⟨p0,a⟩ ⟨q0,execute a (early++middle++late)⟩ := by
  have hsubE : early.Sublist (early++middle++late) := by
    exact (List.sublist_append_left early middle).trans (List.sublist_append_left _ late)
  have hsubML : (middle++late).Sublist (early++middle++late) := by
    rw [List.append_assoc]; exact List.sublist_append_right _ _
  have hsubM : middle.Sublist (early++middle++late) :=
    (List.sublist_append_left middle late).trans hsubML
  have hsubL : late.Sublist (early++middle++late) :=
    List.sublist_append_right _ _
  have wellE := well.sub hsubE
  have wellM := well.sub hsubM
  have wellL := well.sub hsubL
  have readyE : Ready a early := fun e he => ready e (hsubE.subset he)
  have readyML : Ready (execute a early) (middle++late) := by
    apply ready_after_prefix
    · simpa [List.append_assoc] using well
    · simpa [List.append_assoc] using ready
  have readyM : Ready (execute a early) middle := fun e he =>
    readyML e (List.mem_append.mpr (.inl he))
  have readyL : Ready (execute (execute a early) middle) late :=
    ready_after_prefix _ middle late (well.sub hsubML) readyML
  let a1 := execute a early
  let a2 := execute a1 middle
  have hp := execute_legal (d:=d) (adj:=adj) p0 a early wellE readyE safeE
  have hm := execute_legal (d:=d) (adj:=adj) z a1 middle wellM readyM safeM
  have hl := execute_legal (d:=d) (adj:=adj) q0 a2 late wellL readyL safeL
  have pE1 : p0∉src early := by
    intro hx; rcases List.mem_map.mp hx with ⟨e,he,eq⟩
    exact (safeE e he).1 eq
  have pE2 : p0∉dst early := by
    intro hx; rcases List.mem_map.mp hx with ⟨e,he,eq⟩
    exact (safeE e he).2.1 eq
  have pfree : a1 p0=true := (execute_unchanged a early pE1 pE2).trans entryP
  have vE1 : v∉src early := fun hx => fixedV.1 ((hsubE.map Prod.fst).subset hx)
  have vE2 : v∉dst early := fun hx => fixedV.2 ((hsubE.map Prod.snd).subset hx)
  have zE1 : z∉src early := fun hx => fixedZ.1 ((hsubE.map Prod.fst).subset hx)
  have zE2 : z∉dst early := fun hx => fixedZ.2 ((hsubE.map Prod.snd).subset hx)
  have vM1 : v∉src middle := fun hx => fixedV.1 ((hsubM.map Prod.fst).subset hx)
  have vM2 : v∉dst middle := fun hx => fixedV.2 ((hsubM.map Prod.snd).subset hx)
  have zM1 : z∉src middle := fun hx => fixedZ.1 ((hsubM.map Prod.fst).subset hx)
  have zM2 : z∉dst middle := fun hx => fixedZ.2 ((hsubM.map Prod.snd).subset hx)
  have vfree : a1 v=true := (execute_unchanged a early vE1 vE2).trans entryV
  have zfree : a1 z=true := (execute_unchanged a early zE1 zE2).trans entryZ
  have vfree2 : a2 v=true := (execute_unchanged a1 middle vM1 vM2).trans vfree
  have zfree2 : a2 z=true := (execute_unchanged a1 middle zM1 zM2).trans zfree
  have qfree : a2 q0=true := by
    have hx := execute_unchanged a2 late lateQ.1 lateQ.2
    have hy : execute a2 late q0=true := by
      simpa [a1,a2,execute_append] using exitQ
    exact hx.symm.trans hy
  have pMove : Plan d avoid adj 2 ⟨p0,a1⟩ ⟨z,a1⟩ :=
    Plan.robot adj1 pfree vfree (Plan.robot adj2 vfree zfree (Plan.nil _))
  have qMove : Plan d avoid adj 2 ⟨z,a2⟩ ⟨q0,a2⟩ :=
    Plan.robot adj3 zfree2 vfree2 (Plan.robot adj4 vfree2 qfree (Plan.nil _))
  have combined := ((((hp.append pMove).append hm).append qMove).append hl)
  have eq : cost d early+2+cost d middle+2+cost d late=
      cost d (early++middle++late)+4 := by
    simp only [cost_append]; omega
  rw [eq] at combined
  simpa [a1,a2,execute_append] using combined


theorem partition3 (phase : Pair → Fin 3) (p : PairList Nat) :
    ∃ e m l : PairList Nat, p.Perm (e++m++l) ∧
      (∀ x∈e, phase x=0) ∧ (∀ x∈m, phase x=1) ∧ (∀ x∈l, phase x=2) := by
  induction p with
  | nil => exact ⟨[],[],[],List.Perm.refl _,by simp,by simp,by simp⟩
  | cons x p ih =>
    rcases ih with ⟨e,m,l,h,he,hm,hl⟩
    by_cases h0 : phase x=0
    · refine ⟨x::e,m,l,List.Perm.cons x h,?_,hm,hl⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h0
      · exact he y hy
    · by_cases h1 : phase x=1
      · have hp : (x::(e++m++l)).Perm (e++(x::m)++l) := by
          simpa [List.append_assoc] using (List.perm_middle (a:=x) (l₁:=e) (l₂:=m++l)).symm
        refine ⟨e,x::m,l,(List.Perm.cons x h).trans hp,he,?_,hl⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h1
        · exact hm y hy
      · have h2 : phase x=2 := by
          have hv := (phase x).isLt
          have h0' : (phase x).val≠0 := fun h => h0 (Fin.ext h)
          have h1' : (phase x).val≠1 := fun h => h1 (Fin.ext h)
          exact Fin.ext (by omega)
        refine ⟨e,m,x::l,(List.Perm.cons x h).trans (List.perm_middle (a:=x) (l₁:=e++m) (l₂:=l)).symm,he,hm,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h2
        · exact hl y hy

-- Relative geometry after removing the central fork v. P is the
-- incoming branch, Z is the side branch containing the chosen parking
-- vertex z. The outgoing neighbour q0 belongs to neither branch.
structure Geometry (P Z : Nat→Prop) (p0 z q0 : Nat) (avoid : Nat→Nat→Nat→Prop) : Prop where
  pP : P p0
  zZ : Z z
  qNotP : ¬P q0
  qNotZ : ¬Z q0
  apart : ∀ x, P x → ¬Z x
  early : ∀ x y, ¬P x → ¬P y → avoid p0 x y
  middle : ∀ x y, ¬Z x → ¬Z y → avoid z x y
  late : ∀ x y, (P x ∨ Z x) → (P y ∨ Z y) → avoid q0 x y

def phaseOf (P Z : Nat→Prop) [DecidablePred P] [DecidablePred Z] (e : Pair) : Fin 3 :=
  if Z e.1 ∨ Z e.2 then
    if P e.1 ∨ P e.2 then 2 else 0
  else 1

theorem geometry_partition (P Z : Nat→Prop) {p0 z q0 : Nat}
    (geo : Geometry P Z p0 z q0 avoid) (p : PairList Nat) :
    ∃ e m l, p.Perm (e++m++l) ∧
      Safe p0 e avoid ∧ Safe z m avoid ∧ Safe q0 l avoid ∧
      q0∉src l ∧ q0∉dst l := by
  classical
  rcases partition3 (phaseOf P Z) p with ⟨e,m,l,h,he,hm,hl⟩
  have hlate : ∀ x∈l, (P x.1 ∨ Z x.1) ∧ (P x.2 ∨ Z x.2) := by
    intro x hx
    have h := hl x hx
    have hz : Z x.1 ∨ Z x.2 := by
      by_cases hh : Z x.1 ∨ Z x.2
      · exact hh
      · simp [phaseOf,hh] at h
    have hp : P x.1 ∨ P x.2 := by
      by_cases hh : P x.1 ∨ P x.2
      · exact hh
      · simp [phaseOf,hz,hh] at h
    rcases hz with hz|hz <;> rcases hp with hp|hp
    · exact False.elim (geo.apart x.1 hp hz)
    · exact ⟨.inr hz,.inl hp⟩
    · exact ⟨.inl hp,.inr hz⟩
    · exact False.elim (geo.apart x.2 hp hz)
  refine ⟨e,m,l,h,?_,?_,?_,?_,?_⟩
  · intro x hx
    have h := he x hx
    have hp : ¬(P x.1 ∨ P x.2) := by
      intro hh
      by_cases hz : Z x.1 ∨ Z x.2 <;> simp [phaseOf,hh,hz] at h
    have hn1 : ¬P x.1 := fun h => hp (.inl h)
    have hn2 : ¬P x.2 := fun h => hp (.inr h)
    exact ⟨fun eq=>hn1 (eq.symm ▸ geo.pP),fun eq=>hn2 (eq.symm ▸ geo.pP),geo.early _ _ hn1 hn2⟩
  · intro x hx
    have h := hm x hx
    have hz : ¬(Z x.1 ∨ Z x.2) := by
      intro hh
      by_cases hp : P x.1 ∨ P x.2 <;> simp [phaseOf,hh,hp] at h
    have hn1 : ¬Z x.1 := fun h => hz (.inl h)
    have hn2 : ¬Z x.2 := fun h => hz (.inr h)
    exact ⟨fun eq=>hn1 (eq.symm ▸ geo.zZ),fun eq=>hn2 (eq.symm ▸ geo.zZ),geo.middle _ _ hn1 hn2⟩
  · intro x hx
    rcases hlate x hx with ⟨h1,h2⟩
    have hn : ¬(P q0 ∨ Z q0) := fun h => h.elim geo.qNotP geo.qNotZ
    exact ⟨fun eq=>hn (eq ▸ h1),fun eq=>hn (eq ▸ h2),geo.late _ _ h1 h2⟩
  · intro hx
    rcases List.mem_map.mp hx with ⟨x,hx,eq⟩
    rcases hlate x hx with ⟨h1,_⟩
    rw [eq] at h1
    exact h1.elim geo.qNotP geo.qNotZ
  · intro hx
    rcases List.mem_map.mp hx with ⟨x,hx,eq⟩
    rcases hlate x hx with ⟨_,h2⟩
    rw [eq] at h2
    exact h2.elim geo.qNotP geo.qNotZ

theorem exact_effect (a b : Holes) (p : PairList Nat) (well : Well p)
    (hs : ∀ x, x∈src p ↔ a x=true ∧ b x=false)
    (ht : ∀ x, x∈dst p ↔ a x=false ∧ b x=true) :
    execute a p=b := by
  funext x
  by_cases hsrc : x∈src p
  · rw [execute_src a p well hsrc]
    exact ((hs x).mp hsrc).2.symm
  · by_cases hdst : x∈dst p
    · rw [execute_dst a p well hdst]
      exact ((ht x).mp hdst).2.symm
    · rw [execute_unchanged a p hsrc hdst]
      cases ha : a x <;> cases hb : b x
      · rfl
      · exact False.elim (hdst ((ht x).mpr ⟨ha,hb⟩))
      · exact False.elim (hsrc ((hs x).mpr ⟨ha,hb⟩))
      · rfl

-- Given the prepared entry and exit configurations, choose the three
-- phases automatically from the tree branch geometry. Common holes
-- are not moved; all other pairs are disjoint.
theorem local_staged_execution (P Z : Nat→Prop) (a b : Holes)
    (p : PairList Nat) (p0 v z q0 : Nat)
    (geo : Geometry P Z p0 z q0 avoid)
    (well : Well p)
    (hs : ∀ x, x∈src p ↔ a x=true ∧ b x=false)
    (ht : ∀ x, x∈dst p ↔ a x=false ∧ b x=true)
    (adj1 : adj p0 v) (adj2 : adj v z) (adj3 : adj z v) (adj4 : adj v q0)
    (entryP : a p0=true) (entryV : a v=true) (entryZ : a z=true)
    (exitV : b v=true) (exitZ : b z=true) (exitQ : b q0=true) :
    Plan d avoid adj (cost d p+4) ⟨p0,a⟩ ⟨q0,b⟩ := by
  rcases geometry_partition P Z geo p with ⟨early,middle,late,hperm,sE,sM,sL,hq1,hq2⟩
  let q := early++middle++late
  have hqwell := well.of_perm hperm
  have hqs : ∀ x, x∈src q ↔ a x=true ∧ b x=false :=
    fun x => (hperm.map Prod.fst).mem_iff.symm.trans (hs x)
  have hqt : ∀ x, x∈dst q ↔ a x=false ∧ b x=true :=
    fun x => (hperm.map Prod.snd).mem_iff.symm.trans (ht x)
  have ready : Ready a q := by
    intro e he
    exact ⟨((hqs e.1).mp (List.mem_map.mpr ⟨e,he,rfl⟩)).1,
      ((hqt e.2).mp (List.mem_map.mpr ⟨e,he,rfl⟩)).1⟩
  have final := exact_effect a b q hqwell hqs hqt
  have fixedV : v∉src q ∧ v∉dst q := by
    constructor
    · intro hv; have hh := ((hqs v).mp hv).2; rw [exitV] at hh; contradiction
    · intro hv; have hh := ((hqt v).mp hv).1; rw [entryV] at hh; contradiction
  have fixedZ : z∉src q ∧ z∉dst q := by
    constructor
    · intro hz; have hh := ((hqs z).mp hz).2; rw [exitZ] at hh; contradiction
    · intro hz; have hh := ((hqt z).mp hz).1; rw [entryZ] at hh; contradiction
  have hh := staged_replacement (d:=d) a early middle late p0 v z q0
    hqwell ready sE sM sL adj1 adj2 adj3 adj4 entryP entryV entryZ
    fixedV fixedZ (by change execute a q q0=true; rw [final]; exact exitQ) ⟨hq1,hq2⟩
  change Plan d avoid adj (cost d q+4) ⟨p0,a⟩ ⟨q0,execute a q⟩ at hh
  rw [final,←cost_perm d hperm] at hh
  exact hh

#print axioms staged_replacement
#print axioms local_staged_execution
end P2775Staged
