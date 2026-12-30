import ActualMatching

namespace P2775Trace
open P2775Matching P2775Staged P2775Local

variable {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}

-- The trace lists destinations of individual robot moves, excluding
-- the initial robot position. The numeric index counts obstacles only.
inductive Trace (d : Nat→Nat→Nat) (avoid : Nat→Nat→Nat→Prop)
    (adj : Nat→Nat→Prop) : Nat → List Nat → World → World → Prop where
  | nil (w) : Trace d avoid adj 0 [] w w
  | exchange {r a e o l w} :
      e.1≠e.2 → e.1≠r → e.2≠r →
      a e.1=true → a e.2=false → avoid r e.1 e.2 →
      Trace d avoid adj o l ⟨r,shift a e⟩ w →
      Trace d avoid adj (d e.1 e.2+o) l ⟨r,a⟩ w
  | robot {r v a o l w} :
      adj r v → a r=true → a v=true →
      Trace d avoid adj o l ⟨v,a⟩ w →
      Trace d avoid adj o (v::l) ⟨r,a⟩ w

theorem Trace.append {o p l m s t u}
    (h : Trace d avoid adj o l s t) (j : Trace d avoid adj p m t u) :
    Trace d avoid adj (o+p) (l++m) s u := by
  induction h generalizing p m u with
  | nil w => simpa using j
  | exchange h0 h1 h2 h3 h4 h5 tail ih =>
    simpa only [Nat.add_assoc] using Trace.exchange h0 h1 h2 h3 h4 h5 (ih j)
  | robot h0 h1 h2 tail ih => exact Trace.robot h0 h1 h2 (ih j)

theorem Trace.counted {o l s t} (h : Trace d avoid adj o l s t) :
    P2775Actual.Counted d avoid adj o l.length s t := by
  induction h with
  | nil w => exact .nil _
  | exchange h0 h1 h2 h3 h4 h5 tail ih => exact .exchange h0 h1 h2 h3 h4 h5 ih
  | robot h0 h1 h2 tail ih => exact .robot h0 h1 h2 ih

theorem Trace.total {o l s t} (h : Trace d avoid adj o l s t) :
    Plan d avoid adj (o+l.length) s t := by
  induction h with
  | nil w => exact .nil _
  | exchange h0 h1 h2 h3 h4 h5 tail ih =>
    simpa only [Nat.add_assoc] using Plan.exchange h0 h1 h2 h3 h4 h5 ih
  | robot h0 h1 h2 tail ih =>
    have hh := Plan.robot h0 h1 h2 ih
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem Trace.splitAux {o tr s t} (h : Trace d avoid adj o tr s t) :
    ∀ l m, tr=l++m →
      ∃ q i j, i+j=o ∧ Trace d avoid adj i l s q ∧ Trace d avoid adj j m q t := by
  induction h with
  | nil w =>
    intro l m eq
    have hl : l=[] := by
      have hlen := congrArg List.length eq
      simp at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst l
    simp at eq
    subst m
    exact ⟨w,0,0,rfl,.nil _,.nil _⟩
  | @exchange r a e o tr w h0 h1 h2 h3 h4 h5 tail ih =>
    intro l m eq
    rcases ih l m eq with ⟨q,i,j,hs,hl,hr⟩
    exact ⟨q,d e.1 e.2+i,j,by omega,.exchange h0 h1 h2 h3 h4 h5 hl,hr⟩
  | @robot r u a o tr w h0 h1 h2 tail ih =>
    intro l m eq
    cases l with
    | nil =>
      simp at eq
      subst m
      exact ⟨_,0,o,by omega,.nil _,.robot h0 h1 h2 tail⟩
    | cons v l =>
      have he : u=v ∧ tr=l++m := by simpa using eq
      rw [←he.1]
      rcases ih l m he.2 with ⟨q,i,j,hs,hl,hr⟩
      exact ⟨q,i,j,hs,.robot h0 h1 h2 hl,hr⟩

theorem Trace.split {o l m s t} (h : Trace d avoid adj o (l++m) s t) :
    ∃ q i j, i+j=o ∧ Trace d avoid adj i l s q ∧ Trace d avoid adj j m q t :=
  h.splitAux l m rfl

-- Fixed-board robot journey.
inductive Walk (adj : Nat→Nat→Prop) : Nat → List Nat → Nat → Prop where
  | nil (r) : Walk adj r [] r
  | cons {r v l t} : adj r v → Walk adj v l t → Walk adj r (v::l) t

theorem Walk.end_mem {r l t} (h : Walk adj r l t) : t∈r::l := by
  induction h with
  | nil r => simp
  | cons h tail ih => exact List.mem_cons.mpr (.inr ih)

theorem Walk.run {r l t} (h : Walk adj r l t) (a : Holes)
    (free : ∀ x∈r::l, a x=true) :
    Trace d avoid adj 0 l ⟨r,a⟩ ⟨t,a⟩ := by
  induction h with
  | nil r => exact .nil _
  | @cons r v l t edge tail ih =>
    exact .robot edge (free r (by simp)) (free v (by simp))
      (ih (fun x hx => free x (by simp [hx])))

theorem execute_trace (r : Nat) (a : Holes) (p : PairList Nat)
    (h : Well p) (ready : Ready a p) (safe : Safe r p avoid) :
    Trace d avoid adj (cost d p) [] ⟨r,a⟩ ⟨r,execute a p⟩ := by
  induction p generalizing a with
  | nil => exact .nil _
  | cons e p ih =>
    have he := ready e (by simp)
    have hs := safe e (by simp)
    have ht : Safe r p avoid := fun e' he' => safe e' (List.mem_cons.mpr (.inr he'))
    have htail := ih (shift a e) h.tail (ready_tail_after a e p h ready) ht
    rcases e with ⟨x,y⟩
    exact .exchange h.head.1 hs.1 hs.2.1 he.1 he.2 hs.2.2 htail


-- A staged replacement with arbitrary-length straight entrance/exit
-- journeys, not merely the immediate neighbours of the central fork.
theorem staged_trace
    (a : Holes) (early middle late : PairList Nat)
    (p0 v z q0 : Nat) (ins outs : List Nat)
    (enter : Walk adj p0 ins v) (leave : Walk adj v outs q0)
    (well : Well (early++middle++late))
    (ready : Ready a (early++middle++late))
    (safeE : Safe p0 early avoid) (safeM : Safe z middle avoid) (safeL : Safe q0 late avoid)
    (adj2 : adj v z) (adj3 : adj z v)
    (entry : ∀ x∈p0::ins, a x=true) (entryZ : a z=true)
    (fixedV : v∉src (early++middle++late) ∧ v∉dst (early++middle++late))
    (fixedZ : z∉src (early++middle++late) ∧ z∉dst (early++middle++late))
    (exit : ∀ x∈v::outs, execute a (early++middle++late) x=true)
    (keepE : ∀ x∈p0::ins, x∉src early ∧ x∉dst early)
    (keepL : ∀ x∈v::outs, x∉src late ∧ x∉dst late) :
    Trace d avoid adj (cost d (early++middle++late)) (ins++[z,v]++outs)
      ⟨p0,a⟩ ⟨q0,execute a (early++middle++late)⟩ := by
  have hsubE : early.Sublist (early++middle++late) :=
    (List.sublist_append_left early middle).trans (List.sublist_append_left _ late)
  have hsubML : (middle++late).Sublist (early++middle++late) := by
    rw [List.append_assoc]; exact List.sublist_append_right _ _
  have hsubM : middle.Sublist (early++middle++late) :=
    (List.sublist_append_left middle late).trans hsubML
  have hsubL : late.Sublist (early++middle++late) := List.sublist_append_right _ _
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
  have hp := execute_trace (d:=d) (adj:=adj) p0 a early wellE readyE safeE
  have hm := execute_trace (d:=d) (adj:=adj) z a1 middle wellM readyM safeM
  have hl := execute_trace (d:=d) (adj:=adj) q0 a2 late wellL readyL safeL
  have efree : ∀ x∈p0::ins, a1 x=true := by
    intro x hx
    exact (execute_unchanged a early (keepE x hx).1 (keepE x hx).2).trans (entry x hx)
  have vfree : a1 v=true := efree v enter.end_mem
  have zfree : a1 z=true := (execute_unchanged a early
      (fun hx => fixedZ.1 ((hsubE.map Prod.fst).subset hx))
      (fun hx => fixedZ.2 ((hsubE.map Prod.snd).subset hx))).trans entryZ
  have zfree2 : a2 z=true := (execute_unchanged a1 middle
      (fun hx => fixedZ.1 ((hsubM.map Prod.fst).subset hx))
      (fun hx => fixedZ.2 ((hsubM.map Prod.snd).subset hx))).trans zfree
  have ofree : ∀ x∈v::outs, a2 x=true := by
    intro x hx
    have eq := execute_unchanged a2 late (keepL x hx).1 (keepL x hx).2
    have hy : execute a2 late x=true := by simpa [a1,a2,execute_append] using exit x hx
    exact eq.symm.trans hy
  have pMove := enter.run (d:=d) (avoid:=avoid) a1 efree
  have pPark : Trace d avoid adj 0 [z] ⟨v,a1⟩ ⟨z,a1⟩ :=
    .robot adj2 vfree zfree (.nil _)
  have qPark : Trace d avoid adj 0 [v] ⟨z,a2⟩ ⟨v,a2⟩ :=
    .robot adj3 zfree2 (ofree v (by simp)) (.nil _)
  have qMove := leave.run (d:=d) (avoid:=avoid) a2 ofree
  have hh := ((((((hp.append pMove).append pPark).append hm).append qPark).append qMove).append hl)
  simpa [a1,a2,execute_append,cost_append,List.append_assoc,Nat.add_assoc] using hh

-- A phase classifier also certifies that all entrance-side points are
-- untouched by early exchanges and all exit-side points by late ones.
theorem partition_with_ends (P Z : Nat→Prop) {p0 z q0 : Nat}
    (geo : Geometry P Z p0 z q0 avoid) (p : PairList Nat) :
    ∃ e m l, p.Perm (e++m++l) ∧
      Safe p0 e avoid ∧ Safe z m avoid ∧ Safe q0 l avoid ∧
      (∀ x, P x → x∉src e ∧ x∉dst e) ∧
      (∀ x, ¬P x → ¬Z x → x∉src l ∧ x∉dst l) := by
  classical
  rcases partition3 (phaseOf P Z) p with ⟨e,m,l,hperm,he,hm,hl⟩
  have heP : ∀ x∈e, ¬P x.1 ∧ ¬P x.2 := by
    intro x hx
    have h := he x hx
    by_cases hp : P x.1 ∨ P x.2
    · by_cases hz : Z x.1 ∨ Z x.2 <;> simp [phaseOf,hp,hz] at h
    · exact ⟨fun h=>hp (.inl h),fun h=>hp (.inr h)⟩
  have hmZ : ∀ x∈m, ¬Z x.1 ∧ ¬Z x.2 := by
    intro x hx
    have h := hm x hx
    by_cases hz : Z x.1 ∨ Z x.2
    · by_cases hp : P x.1 ∨ P x.2 <;> simp [phaseOf,hp,hz] at h
    · exact ⟨fun h=>hz (.inl h),fun h=>hz (.inr h)⟩
  have hlP : ∀ x∈l, (P x.1 ∨ Z x.1) ∧ (P x.2 ∨ Z x.2) := by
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
    · exact False.elim (geo.apart _ hp hz)
    · exact ⟨.inr hz,.inl hp⟩
    · exact ⟨.inl hp,.inr hz⟩
    · exact False.elim (geo.apart _ hp hz)
  refine ⟨e,m,l,hperm,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := heP x hx
    exact ⟨fun eq=>h1 (eq.symm ▸ geo.pP),fun eq=>h2 (eq.symm ▸ geo.pP),geo.early _ _ h1 h2⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := hmZ x hx
    exact ⟨fun eq=>h1 (eq.symm ▸ geo.zZ),fun eq=>h2 (eq.symm ▸ geo.zZ),geo.middle _ _ h1 h2⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := hlP x hx
    have hn : ¬(P q0 ∨ Z q0) := fun h => h.elim geo.qNotP geo.qNotZ
    exact ⟨fun eq=>hn (eq ▸ h1),fun eq=>hn (eq ▸ h2),geo.late _ _ h1 h2⟩
  · intro x hx
    constructor <;> intro h
    · rcases List.mem_map.mp h with ⟨y,hy,eq⟩
      exact (heP y hy).1 (eq.symm ▸ hx)
    · rcases List.mem_map.mp h with ⟨y,hy,eq⟩
      exact (heP y hy).2 (eq.symm ▸ hx)
  · intro x hp hz
    constructor <;> intro h
    · rcases List.mem_map.mp h with ⟨y,hy,eq⟩
      exact ((hlP y hy).1).elim (fun hh => hp (eq ▸ hh)) (fun hh => hz (eq ▸ hh))
    · rcases List.mem_map.mp h with ⟨y,hy,eq⟩
      exact ((hlP y hy).2).elim (fun hh => hp (eq ▸ hh)) (fun hh => hz (eq ▸ hh))


theorem local_trace_execution (P Z : Nat→Prop) (a b : Holes)
    (p : PairList Nat) (p0 v z q0 : Nat)
    (geo : Geometry P Z p0 z q0 avoid)
    (well : Well p)
    (hs : ∀ x, x∈src p ↔ a x=true ∧ b x=false)
    (ht : ∀ x, x∈dst p ↔ a x=false ∧ b x=true)
    (ins outs : List Nat) (enter : Walk adj p0 ins v) (leave : Walk adj v outs q0)
    (adj2 : adj v z) (adj3 : adj z v)
    (entry : ∀ x∈p0::ins, a x=true) (entryZ : a z=true)
    (exit : ∀ x∈v::outs, b x=true) (exitZ : b z=true)
    (enterP : ∀ x∈p0::ins, P x ∨ x=v)
    (leaveQ : ∀ x∈v::outs, ¬P x ∧ ¬Z x) :
    Trace d avoid adj (cost d p) (ins++[z,v]++outs) ⟨p0,a⟩ ⟨q0,b⟩ := by
  rcases partition_with_ends P Z geo p with ⟨early,middle,late,hperm,sE,sM,sL,hpre,hpost⟩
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
    · intro hv; have hh := ((hqs v).mp hv).2; rw [exit v (by simp)] at hh; contradiction
    · intro hv; have hh := ((hqt v).mp hv).1; rw [entry v enter.end_mem] at hh; contradiction
  have fixedZ : z∉src q ∧ z∉dst q := by
    constructor
    · intro hz; have hh := ((hqs z).mp hz).2; rw [exitZ] at hh; contradiction
    · intro hz; have hh := ((hqt z).mp hz).1; rw [entryZ] at hh; contradiction
  have keepE : ∀ x∈p0::ins, x∉src early ∧ x∉dst early := by
    intro x hx
    rcases enterP x hx with hp|rfl
    · exact hpre x hp
    · have he : early.Sublist q :=
        (List.sublist_append_left early middle).trans (List.sublist_append_left _ late)
      exact ⟨fun h=>fixedV.1 ((he.map Prod.fst).subset h),
        fun h=>fixedV.2 ((he.map Prod.snd).subset h)⟩
  have keepL : ∀ x∈v::outs, x∉src late ∧ x∉dst late := by
    intro x hx
    exact hpost x (leaveQ x hx).1 (leaveQ x hx).2
  have hh := staged_trace (d:=d) a early middle late p0 v z q0 ins outs enter leave
    hqwell ready sE sM sL adj2 adj3 entry entryZ fixedV fixedZ
    (by intro x hx; change execute a q x=true; rw [final]; exact exit x hx) keepE keepL
  change Trace d avoid adj (cost d q) (ins++[z,v]++outs) ⟨p0,a⟩ ⟨q0,execute a q⟩ at hh
  rw [final,←cost_perm d hperm] at hh
  exact hh


theorem prepare_trace {Z : Nat→Prop} {A z r : Nat} {p q : PairList Nat} {pivot : Option Nat}
    (he : sourceEdit z p q pivot) (hf : pivotFact Z A z p pivot)
    (nd : (src p).Nodup)
    (access : ∀ x, (Z x ∨ x=A) → x≠r ∧ z≠r ∧ avoid r x z) :
    Trace d avoid adj (prepareFee d z pivot) [] ⟨r,holeSet (src p)⟩ ⟨r,holeSet (src q)⟩ := by
  cases pivot with
  | none =>
    have eq := holeSet_perm (show (src p).Perm (src q) from he)
    rw [eq]
    exact Trace.nil _
  | some x =>
    rcases edit_shift he hf nd with ⟨hne,hx,hz,eq⟩
    have ha := access x hf.2
    have h := Trace.exchange (d:=d) (adj:=adj) hne ha.1 ha.2.1 hx hz ha.2.2 (Trace.nil ⟨r,shift (holeSet (src p)) (x,z)⟩)
    rw [eq] at h
    exact h

-- At the exit, perform the inverse preparation, with the same metric
-- charge by symmetry.
theorem restore_trace {Z : Nat→Prop} {B z r : Nat} {p q : PairList Nat} {pivot : Option Nat}
    (he : sourceEdit z p q pivot) (hf : pivotFact Z B z p pivot)
    (nd : (src p).Nodup) (symm : ∀ a b, d a b=d b a)
    (access : ∀ x, (Z x ∨ x=B) → x≠r ∧ z≠r ∧ avoid r z x) :
    Trace d avoid adj (prepareFee d z pivot) [] ⟨r,holeSet (src q)⟩ ⟨r,holeSet (src p)⟩ := by
  cases pivot with
  | none =>
    have eq := holeSet_perm (show (src p).Perm (src q) from he)
    rw [eq]
    exact Trace.nil _
  | some x =>
    rcases edit_shift he hf nd with ⟨hne,hx,hz,eq⟩
    have ha := access x hf.2
    have hnewz : holeSet (src q) z=true := by rw [←eq]; simp [shift,Ne.symm hne]
    have hnewx : holeSet (src q) x=false := by rw [←eq]; simp [shift]
    have eq' : shift (holeSet (src q)) (z,x)=holeSet (src p) := by
      rw [←eq]; exact shift_undo _ hx hz hne
    have h := Trace.exchange (d:=d) (adj:=adj) (Ne.symm hne) ha.2.1 ha.1 hnewz hnewx ha.2.2
      (Trace.nil ⟨r,shift (holeSet (src q)) (z,x)⟩)
    rw [eq',symm z x] at h
    exact h


theorem prepare_optional_conditional 
    (d : Nat → Nat → Nat) (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c ≤ d a b+d b c)
    (Z : Nat → Prop) (A z : Nat) (p : PairList Nat)
    (ha : A∈src p) (hz : z∈dst p)
    (hs : (src p).Nodup) (hAZ : z∉src p → ¬ Z A) (h2 : d A z≤2)
    (hnear : ∀ x, ¬ Z x → d x A≤d x z) :
    ∃ pivot q, sourceEdit z p q pivot ∧ pivotFact Z A z p pivot ∧
      z∈src q ∧ (src q).Nodup ∧ (dst q).Perm (dst p) ∧
      prepareFee d z pivot+cost d q≤cost d p+surcharge z p := by
  classical
  by_cases hp : z∈src p
  · refine ⟨none,p,List.Perm.refl _,hp,hp,hs,List.Perm.refl _,?_⟩
    simp [prepareFee,surcharge,List.contains_iff_mem.mpr hp]
  · rcases prepare d diag triangle Z A z p ha hz hp hs (hAZ hp) h2 hnear with
      ⟨x,rest,q,hx,ho,hn,ht,hnd,hcost,hzero⟩
    refine ⟨some x,q,⟨rest,ho,hn⟩,⟨hp,hx⟩,hn.mem_iff.mpr (by simp),hnd,ht,?_⟩
    have hfalse : (src p).contains z=false := by
      cases h : (src p).contains z
      · rfl
      · exact False.elim (hp (List.contains_iff_mem.mp h))
    simpa [prepareFee,surcharge,hfalse,hp] using hcost

-- Entry and exit have matchings into the same intermediate hole set.
-- Prepare the side leaf in both boundary configurations, then compose
-- one adjusted matching with the inverse of the other. This proves the
-- cost bound for the replacement transport, with both adjustments paid.
theorem replacement_matching_conditional 
    (d : Nat → Nat → Nat) (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (symm : ∀ a b, d a b=d b a)
    (Z : Nat → Prop) (A B z : Nat) (p q : PairList Nat)
    (ha : A∈src p) (hb : B∈src q)
    (hz : z∈dst p) (hm : (dst p).Perm (dst q))
    (hpnd : (src p).Nodup) (hqnd : (src q).Nodup)
    (haZ : z∉src p → ¬ Z A) (hbZ : z∉src q → ¬ Z B)
    (ha2 : d A z≤2) (hb2 : d B z≤2)
    (hnearA : ∀ x, ¬Z x → d x A≤d x z)
    (hnearB : ∀ x, ¬Z x → d x B≤d x z) :
    ∃ pivotE pivotF p' q' m,
      sourceEdit z p p' pivotE ∧ sourceEdit z q q' pivotF ∧
      pivotFact Z A z p pivotE ∧ pivotFact Z B z q pivotF ∧
      z∈src p' ∧ z∈src q' ∧
      (src p').Nodup ∧ (src q').Nodup ∧
      (src m).Perm (src p') ∧ (dst m).Perm (src q') ∧
      prepareFee d z pivotE + cost d m + prepareFee d z pivotF
        ≤ cost d p+cost d q+surcharge z p+surcharge z q := by
  rcases prepare_optional_conditional d diag triangle Z A z p ha hz hpnd haZ ha2 hnearA with
    ⟨pe,p',hse,hfe,hze,hpnd',hpe,hce⟩
  rcases prepare_optional_conditional d diag triangle Z B z q hb (hm.mem_iff.mp hz) hqnd hbZ hb2 hnearB with
    ⟨pf,q',hsf,hff,hzf,hqnd',hpf,hcf⟩
  have hmp : (dst p').Perm (src (reverseMatch q')) := by
    rw [reverse_src]
    exact hpe.trans (hm.trans hpf.symm)
  rcases compose d triangle p' (reverseMatch q') hmp with ⟨m,hms,hmt,hmc⟩
  rw [reverse_dst] at hmt
  rw [reverse_cost d symm] at hmc
  exact ⟨pe,pf,p',q',m,hse,hsf,hfe,hff,hze,hzf,hpnd',hqnd',hms,hmt,by omega⟩



theorem full_trace_replacement
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (symm : ∀ a b, d a b=d b a)
    (P Z : Nat→Prop) (p0 v z q0 A B : Nat) (p q : PairList Nat)
    (geo : Geometry P Z p0 z q0 avoid)
    (ha : A∈src p) (hb : B∈src q)
    (hz : z∈dst p) (hm : (dst p).Perm (dst q))
    (hpnd : (src p).Nodup) (hqnd : (src q).Nodup)
    (haZ : z∉src p → ¬Z A) (hbZ : z∉src q → ¬Z B)
    (ha2 : d A z≤2) (hb2 : d B z≤2)
    (hnearA : ∀ x, ¬Z x → d x A≤d x z)
    (hnearB : ∀ x, ¬Z x → d x B≤d x z)
    (ins outs : List Nat) (enter : Walk adj p0 ins v) (leave : Walk adj v outs q0)
    (entry : ∀ x∈p0::ins, x∈src p) (exit : ∀ x∈v::outs, x∈src q)
    (enterP : ∀ x∈p0::ins, P x ∨ x=v) (leaveQ : ∀ x∈v::outs, ¬P x ∧ ¬Z x)
    (hnv : ¬Z v) (haP : ¬P A) (hvA : v≠A)
    (hbOut : ∀ x∈v::outs, x≠B)
    (adj2 : adj v z) (adj3 : adj z v)
    (entryAccess : ∀ x, (Z x∨x=A) → x≠p0 ∧ z≠p0 ∧ avoid p0 x z)
    (exitAccess : ∀ x, (Z x∨x=B) → x≠q0 ∧ z≠q0 ∧ avoid q0 z x) :
    ∃ k, Trace d avoid adj k (ins++[z,v]++outs) ⟨p0,holeSet (src p)⟩ ⟨q0,holeSet (src q)⟩ ∧
      k ≤ cost d p+cost d q+surcharge z p+surcharge z q := by
  rcases replacement_matching_conditional d diag triangle symm Z A B z p q ha hb hz hm
    hpnd hqnd haZ hbZ ha2 hb2 hnearA hnearB with
    ⟨pe,pf,p',q',m,hse,hsf,hfe,hff,hze,hzf,hpnd',hqnd',hms,hmt,hcost⟩
  have mndS := hms.nodup_iff.mpr hpnd'
  have mndT := hmt.nodup_iff.mpr hqnd'
  rcases prune_common d diag triangle m mndS mndT with ⟨m',h1,h2,h3,h4,h5⟩
  let a := holeSet (src p')
  let b := holeSet (src q')
  have ds : ∀ x, x∈src m' ↔ a x=true ∧ b x=false := by
    intro x
    rw [h3 x,hms.mem_iff,hmt.mem_iff]
    exact (and_congr (holeSet_true _ _).symm (holeSet_false _ _).symm)
  have dt : ∀ x, x∈dst m' ↔ a x=false ∧ b x=true := by
    intro x
    rw [h4 x,hms.mem_iff,hmt.mem_iff]
    exact (and_comm.trans (and_congr (holeSet_false _ _).symm (holeSet_true _ _).symm))
  have well : Well m' := by
    refine ⟨h1,h2,?_⟩
    intro x hx hy
    have hf := ((ds x).mp hx).2
    have ht := ((dt x).mp hy).2
    rw [hf] at ht
    contradiction
  have eFree : ∀ x∈p0::ins, a x=true := by
    intro x hx
    rcases enterP x hx with hp|rfl
    · exact (holeSet_true _ _).2 (keep_preparation hse hfe (entry x hx) (geo.apart _ hp)
        (fun eq=>haP (eq ▸ hp)))
    · exact (holeSet_true _ _).2 (keep_preparation hse hfe (entry x hx) hnv hvA)
  have eZ : a z=true := (holeSet_true _ _).2 hze
  have fFree : ∀ x∈v::outs, b x=true := by
    intro x hx
    exact (holeSet_true _ _).2 (keep_preparation hsf hff (exit x hx) (leaveQ x hx).2 (hbOut x hx))
  have fZ : b z=true := (holeSet_true _ _).2 hzf
  have mid := local_trace_execution (d:=d) P Z a b m' p0 v z q0 geo well ds dt
    ins outs enter leave adj2 adj3 eFree eZ fFree fZ enterP leaveQ
  have pre := prepare_trace (d:=d) (adj:=adj) hse hfe hpnd entryAccess
  have post := restore_trace (d:=d) (adj:=adj) hsf hff hqnd symm exitAccess
  exact ⟨_,by simpa using (pre.append mid).append post,by omega⟩

-- Critical loop: when B is the equal-depth incoming-side endpoint,
-- either keep exact restoration with no exit surcharge, or omit its
-- two-step cost and leave precisely the one-hole discrepancy.
theorem critical_trace_replacement
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (symm : ∀ a b, d a b=d b a)
    (P Z : Nat→Prop) (p0 v z q0 A B : Nat) (p q : PairList Nat)
    (geo : Geometry P Z p0 z q0 avoid)
    (ha : A∈src p) (hb : B∈src q)
    (hz : z∈dst p) (hm : (dst p).Perm (dst q))
    (hpnd : (src p).Nodup) (hqnd : (src q).Nodup)
    (haZ : ¬Z A) (hbZ : ¬Z B)
    (ha2 : d A z≤2) (hb2 : d B z=2)
    (hnearA : ∀ x, ¬Z x → d x A≤d x z)
    (hnearB : ∀ x, ¬Z x → d x B≤d x z)
    (ins outs : List Nat) (enter : Walk adj p0 ins v) (leave : Walk adj v outs q0)
    (entry : ∀ x∈p0::ins, x∈src p) (exit : ∀ x∈v::outs, x∈src q)
    (enterP : ∀ x∈p0::ins, P x ∨ x=v) (leaveQ : ∀ x∈v::outs, ¬P x ∧ ¬Z x)
    (hnv : ¬Z v) (haP : ¬P A) (hvA : v≠A)
    (hbOut : ∀ x∈v::outs, x≠B)
    (adj2 : adj v z) (adj3 : adj z v)
    (entryAccess : ∀ x, (Z x∨x=A) → x≠p0 ∧ z≠p0 ∧ avoid p0 x z)
    (exitAccess : ∀ x, (Z x∨x=B) → x≠q0 ∧ z≠q0 ∧ avoid q0 z x) :
    (∃ k, Trace d avoid adj k (ins++[z,v]++outs) ⟨p0,holeSet (src p)⟩ ⟨q0,holeSet (src q)⟩ ∧
        k ≤ cost d p+cost d q+surcharge z p) ∨
    (∃ k, Trace d avoid adj k (ins++[z,v]++outs) ⟨p0,holeSet (src p)⟩
        ⟨q0,shift (holeSet (src q)) (B,z)⟩ ∧
        k ≤ cost d p+cost d q+surcharge z p ∧
        holeSet (src q) B=true ∧ holeSet (src q) z=false) := by
  rcases prepare_optional d diag triangle Z A z p ha hz hpnd haZ ha2 hnearA with
    ⟨pe,p',hse,hfe,hze,hpnd',hpe,hce⟩
  rcases prepare_critical d diag triangle Z B z q hb (hm.mem_iff.mp hz) hqnd hbZ (by omega) hnearB with
    ⟨pf,q',hsf,hff,hzf,hqnd',hpf,hcf⟩
  have hmp : (dst p').Perm (src (reverseMatch q')) := by
    rw [reverse_src]
    exact hpe.trans (hm.trans hpf.symm)
  rcases compose d triangle p' (reverseMatch q') hmp with ⟨m,hms,hmt,hmc⟩
  rw [reverse_dst] at hmt
  rw [reverse_cost d symm] at hmc
  have mndS := hms.nodup_iff.mpr hpnd'
  have mndT := hmt.nodup_iff.mpr hqnd'
  rcases prune_common d diag triangle m mndS mndT with ⟨m',h1,h2,h3,h4,h5⟩
  let a := holeSet (src p')
  let b := holeSet (src q')
  have ds : ∀ x, x∈src m' ↔ a x=true ∧ b x=false := by
    intro x
    rw [h3 x,hms.mem_iff,hmt.mem_iff]
    exact (and_congr (holeSet_true _ _).symm (holeSet_false _ _).symm)
  have dt : ∀ x, x∈dst m' ↔ a x=false ∧ b x=true := by
    intro x
    rw [h4 x,hms.mem_iff,hmt.mem_iff]
    exact (and_comm.trans (and_congr (holeSet_false _ _).symm (holeSet_true _ _).symm))
  have well : Well m' := by
    refine ⟨h1,h2,?_⟩
    intro x hx hy
    have hf := ((ds x).mp hx).2
    have ht := ((dt x).mp hy).2
    rw [hf] at ht
    contradiction
  have eFree : ∀ x∈p0::ins, a x=true := by
    intro x hx
    rcases enterP x hx with hp|rfl
    · exact (holeSet_true _ _).2 (keep_preparation hse hfe (entry x hx) (geo.apart _ hp)
        (fun eq=>haP (eq ▸ hp)))
    · exact (holeSet_true _ _).2 (keep_preparation hse hfe (entry x hx) hnv hvA)
  have eZ : a z=true := (holeSet_true _ _).2 hze
  have fFree : ∀ x∈v::outs, b x=true := by
    intro x hx
    exact (holeSet_true _ _).2 (keep_preparation hsf hff (exit x hx) (leaveQ x hx).2 (hbOut x hx))
  have fZ : b z=true := (holeSet_true _ _).2 hzf
  have mid := local_trace_execution (d:=d) P Z a b m' p0 v z q0 geo well ds dt
    ins outs enter leave adj2 adj3 eFree eZ fFree fZ enterP leaveQ
  have pre := prepare_trace (d:=d) (adj:=adj) hse hfe hpnd entryAccess
  by_cases hB : pf = some B
  · subst pf
    have heq := edit_shift hsf hff hqnd
    have hplan := pre.append mid
    change Trace d avoid adj _ _ _ ⟨q0,holeSet (src q')⟩ at hplan
    rw [←heq.2.2.2] at hplan
    have hqcost : cost d q'≤cost d q := by
      simp [prepareFee,criticalCharge,hb2] at hcf; omega
    exact .inr ⟨_,hplan,by omega,heq.2.1,heq.2.2.1⟩
  · have post := restore_trace (d:=d) (adj:=adj) hsf hff hqnd symm exitAccess
    have hqcost : prepareFee d z pf+cost d q'≤cost d q := by
      simpa [criticalCharge,hB] using hcf
    exact .inl ⟨_,by simpa using (pre.append mid).append post,by omega⟩

theorem replace_actual_trace
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (symm : ∀ a b, d a b=d b a)
    (P Z : Nat→Prop) (p0 v z q0 A B : Nat)
    (a b : Holes) (mid : World) (o₁ o₂ c₁ c₂ : Nat)
    (first : P2775Actual.Counted d avoid adj o₁ c₁ ⟨p0,a⟩ mid)
    (second : P2775Actual.Counted d avoid adj o₂ c₂ mid ⟨q0,b⟩)
    (E : List Nat) (hE : E.Nodup) (eSet : holeSet E=a)
    (geo : Geometry P Z p0 z q0 avoid)
    (ha : a A=true) (hb : b B=true) (hz : mid.holes z=true)
    (haZ : a z=false → ¬Z A) (hbZ : b z=false → ¬Z B)
    (ha2 : d A z≤2) (hb2 : d B z≤2)
    (hnearA : ∀ x, ¬Z x → d x A≤d x z)
    (hnearB : ∀ x, ¬Z x → d x B≤d x z)
    (ins outs : List Nat) (enter : Walk adj p0 ins v) (leave : Walk adj v outs q0)
    (entry : ∀ x∈p0::ins, a x=true) (exit : ∀ x∈v::outs, b x=true)
    (enterP : ∀ x∈p0::ins, P x ∨ x=v) (leaveQ : ∀ x∈v::outs, ¬P x ∧ ¬Z x)
    (hnv : ¬Z v) (haP : ¬P A) (hvA : v≠A)
    (hbOut : ∀ x∈v::outs, x≠B)
    (adj2 : adj v z) (adj3 : adj z v)
    (entryAccess : ∀ x, (Z x∨x=A) → x≠p0 ∧ z≠p0 ∧ avoid p0 x z)
    (exitAccess : ∀ x, (Z x∨x=B) → x≠q0 ∧ z≠q0 ∧ avoid q0 z x) :
    ∃ k, Trace d avoid adj k (ins++[z,v]++outs) ⟨p0,a⟩ ⟨q0,b⟩ ∧
      k ≤ o₁+o₂+(if a z then 0 else 2)+(if b z then 0 else 2) := by
  rcases P2775Actual.matching_of_plan diag triangle first E hE eSet with
    ⟨M,p,hM,mSet,hps,hpt,hpc⟩
  rcases P2775Actual.matching_of_plan diag triangle second M hM mSet with
    ⟨F,forward,hF,fSet,hqs,hqt,hqc⟩
  let q := reverseMatch forward
  have hqS : (src q).Perm F := by simpa [q,reverse_src] using hqt
  have hqT : (dst q).Perm M := by simpa [q,reverse_dst] using hqs
  have hpSet := (holeSet_perm hps).trans eSet
  have hmSet := (holeSet_perm hpt).trans mSet
  have hqSet := (holeSet_perm hqS).trans fSet
  have ha' : A∈src p := (holeSet_true _ _).mp (by rw [hpSet];exact ha)
  have hb' : B∈src q := (holeSet_true _ _).mp (by rw [hqSet];exact hb)
  have hz' : z∈dst p := (holeSet_true _ _).mp (by rw [hmSet];exact hz)
  have e' : ∀ x∈p0::ins, x∈src p := by
    intro x hx; exact (holeSet_true _ _).mp (by rw [hpSet];exact entry x hx)
  have f' : ∀ x∈v::outs, x∈src q := by
    intro x hx; exact (holeSet_true _ _).mp (by rw [hqSet];exact exit x hx)
  rcases full_trace_replacement diag triangle symm P Z p0 v z q0 A B p q geo
    ha' hb' hz' (hpt.trans hqT.symm)
    (hps.nodup_iff.mpr hE) (hqS.nodup_iff.mpr hF)
    (fun h=>haZ (by rw [←hpSet]; exact (holeSet_false _ _).mpr h))
    (fun h=>hbZ (by change { robot := q0, holes := b : World }.holes z=false; rw [←hqSet]; exact (holeSet_false _ _).mpr h))
    ha2 hb2 hnearA hnearB ins outs enter leave e' f' enterP leaveQ
    hnv haP hvA hbOut adj2 adj3 entryAccess exitAccess with
      ⟨k,hplan,hcost⟩
  rw [hpSet,hqSet] at hplan
  have hqcost : cost d q≤o₂ := by simpa [q,reverse_cost d symm] using hqc
  have hse : surcharge z p=(if a z then 0 else 2) := by
    unfold surcharge
    change (if holeSet (src p) z then 0 else 2) = _
    rw [hpSet]
  have hsf : surcharge z q=(if b z then 0 else 2) := by
    unfold surcharge
    change (if holeSet (src q) z then 0 else 2) = _
    rw [hqSet]
  rw [hse,hsf] at hcost
  exact ⟨k,hplan,by omega⟩

theorem replace_actual_critical_trace
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (symm : ∀ a b, d a b=d b a)
    (P Z : Nat→Prop) (p0 v z q0 A B : Nat)
    (a b : Holes) (mid : World) (o₁ o₂ c₁ c₂ : Nat)
    (first : P2775Actual.Counted d avoid adj o₁ c₁ ⟨p0,a⟩ mid)
    (second : P2775Actual.Counted d avoid adj o₂ c₂ mid ⟨q0,b⟩)
    (E : List Nat) (hE : E.Nodup) (eSet : holeSet E=a)
    (geo : Geometry P Z p0 z q0 avoid)
    (ha : a A=true) (hb : b B=true) (hz : mid.holes z=true)
    (haZ : ¬Z A) (hbZ : ¬Z B)
    (ha2 : d A z≤2) (hb2 : d B z=2)
    (hnearA : ∀ x, ¬Z x → d x A≤d x z)
    (hnearB : ∀ x, ¬Z x → d x B≤d x z)
    (ins outs : List Nat) (enter : Walk adj p0 ins v) (leave : Walk adj v outs q0)
    (entry : ∀ x∈p0::ins, a x=true) (exit : ∀ x∈v::outs, b x=true)
    (enterP : ∀ x∈p0::ins, P x ∨ x=v) (leaveQ : ∀ x∈v::outs, ¬P x ∧ ¬Z x)
    (hnv : ¬Z v) (haP : ¬P A) (hvA : v≠A)
    (hbOut : ∀ x∈v::outs, x≠B)
    (adj2 : adj v z) (adj3 : adj z v)
    (entryAccess : ∀ x, (Z x∨x=A) → x≠p0 ∧ z≠p0 ∧ avoid p0 x z)
    (exitAccess : ∀ x, (Z x∨x=B) → x≠q0 ∧ z≠q0 ∧ avoid q0 z x) :
    (∃ k, Trace d avoid adj k (ins++[z,v]++outs) ⟨p0,a⟩ ⟨q0,b⟩ ∧
      k ≤ o₁+o₂+(if a z then 0 else 2)) ∨
    (∃ k, Trace d avoid adj k (ins++[z,v]++outs) ⟨p0,a⟩ ⟨q0,shift b (B,z)⟩ ∧
      k ≤ o₁+o₂+(if a z then 0 else 2) ∧ b B=true ∧ b z=false) := by
  rcases P2775Actual.matching_of_plan diag triangle first E hE eSet with
    ⟨M,p,hM,mSet,hps,hpt,hpc⟩
  rcases P2775Actual.matching_of_plan diag triangle second M hM mSet with
    ⟨F,forward,hF,fSet,hqs,hqt,hqc⟩
  let q := reverseMatch forward
  have hqS : (src q).Perm F := by simpa [q,reverse_src] using hqt
  have hqT : (dst q).Perm M := by simpa [q,reverse_dst] using hqs
  have hpSet := (holeSet_perm hps).trans eSet
  have hmSet := (holeSet_perm hpt).trans mSet
  have hqSet := (holeSet_perm hqS).trans fSet
  have ha' : A∈src p := (holeSet_true _ _).mp (by rw [hpSet];exact ha)
  have hb' : B∈src q := (holeSet_true _ _).mp (by rw [hqSet];exact hb)
  have hz' : z∈dst p := (holeSet_true _ _).mp (by rw [hmSet];exact hz)
  have e' : ∀ x∈p0::ins, x∈src p := by
    intro x hx; exact (holeSet_true _ _).mp (by rw [hpSet];exact entry x hx)
  have f' : ∀ x∈v::outs, x∈src q := by
    intro x hx; exact (holeSet_true _ _).mp (by rw [hqSet];exact exit x hx)
  have hcrit := critical_trace_replacement diag triangle symm P Z p0 v z q0 A B p q geo
    ha' hb' hz' (hpt.trans hqT.symm)
    (hps.nodup_iff.mpr hE) (hqS.nodup_iff.mpr hF)
    haZ hbZ ha2 hb2 hnearA hnearB ins outs enter leave e' f' enterP leaveQ
    hnv haP hvA hbOut adj2 adj3 entryAccess exitAccess
  have hqcost : cost d q≤o₂ := by simpa [q,reverse_cost d symm] using hqc
  have hse : surcharge z p=(if a z then 0 else 2) := by
    unfold surcharge
    change (if holeSet (src p) z then 0 else 2) = _
    rw [hpSet]
  rcases hcrit with ⟨k,hplan,hcost⟩|⟨k,hplan,hcost,hb1,hb0⟩
  · rw [hpSet,hqSet] at hplan
    rw [hse] at hcost
    exact .inl ⟨k,hplan,by omega⟩
  · rw [hpSet,hqSet] at hplan
    rw [hse] at hcost
    rw [hqSet] at hb1 hb0
    exact .inr ⟨k,hplan,by omega,hb1,hb0⟩



#print axioms Trace.split
#print axioms staged_trace
#print axioms local_trace_execution
#print axioms full_trace_replacement
#print axioms critical_trace_replacement
#print axioms replace_actual_trace
#print axioms replace_actual_critical_trace
end P2775Trace
