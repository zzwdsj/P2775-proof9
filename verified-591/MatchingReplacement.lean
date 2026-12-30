import Std

namespace P2775Matching

variable {V : Type}
abbrev PairList (V : Type) := List (V × V)

def src (p : PairList V) : List V := p.map Prod.fst
def dst (p : PairList V) : List V := p.map Prod.snd

def cost (d : V → V → Nat) : PairList V → Nat
  | [] => 0
  | (a,b)::p => d a b + cost d p

theorem cost_perm (d : V → V → Nat) {p q : PairList V}
    (h : p.Perm q) : cost d p = cost d q := by
  induction h with
  | nil => rfl
  | cons x h ih => rcases x with ⟨a,b⟩; simp [cost,ih]
  | swap x y l =>
    rcases x with ⟨a,b⟩; rcases y with ⟨c,e⟩
    simp only [cost]
    omega
  | trans p q ih1 ih2 => exact ih1.trans ih2

theorem pull_front {A : Type} {x : A} {xs : List A} (h : x ∈ xs) :
    ∃ rest, xs.Perm (x::rest) := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with heq | hmem
    · subst y
      exact ⟨ys,List.Perm.refl _⟩
    · rcases ih hmem with ⟨r,hr⟩
      exact ⟨y::r,(List.Perm.cons y hr).trans (List.Perm.swap x y r)⟩

theorem pull_src {p : PairList V} {x : V} (h : x ∈ src p) :
    ∃ y r, p.Perm ((x,y)::r) := by
  rcases List.mem_map.mp h with ⟨⟨a,b⟩,hm,heq⟩
  change a=x at heq
  subst a
  rcases pull_front hm with ⟨r,hr⟩
  exact ⟨b,r,hr⟩

theorem pull_dst {p : PairList V} {z : V} (h : z ∈ dst p) :
    ∃ x r, p.Perm ((x,z)::r) := by
  rcases List.mem_map.mp h with ⟨⟨a,b⟩,hm,heq⟩
  change b=z at heq
  subst b
  rcases pull_front hm with ⟨r,hr⟩
  exact ⟨a,r,hr⟩

-- Composition of arbitrary integral matchings, not just optimal ones.
-- Reorder the second matching by the destination order of the first.
-- Produces exactly the expected source/destination multisets.
theorem compose (d : V → V → Nat)
    (triangle : ∀ a b c, d a c ≤ d a b + d b c)
    (p q : PairList V) (h : (dst p).Perm (src q)) :
    ∃ r : PairList V, (src r).Perm (src p) ∧
      (dst r).Perm (dst q) ∧ cost d r ≤ cost d p + cost d q := by
  induction p generalizing q with
  | nil =>
    have len := h.length_eq
    simp [src,dst] at len
    have eq : q=[] := List.length_eq_zero_iff.mp len.symm
    subst q
    exact ⟨[],List.Perm.refl _,List.Perm.refl _,by simp [cost]⟩
  | cons x p ih =>
    rcases x with ⟨a,b⟩
    have hb : b ∈ src q := h.mem_iff.mp (by simp [dst])
    rcases pull_src hb with ⟨c,q',hq⟩
    have hpq : (b::dst p).Perm (b::src q') := by
      have hh := h.trans (hq.map Prod.fst)
      exact hh
    rcases ih q' hpq.cons_inv with ⟨r,hs,ht,hcost⟩
    refine ⟨(a,c)::r, ?_, ?_, ?_⟩
    · exact List.Perm.cons a hs
    · exact (List.Perm.cons c ht).trans (hq.map Prod.snd).symm
    · have hc := cost_perm d hq
      have htri := triangle a b c
      simp only [cost] at *
      omega

-- Both old and new matching source lists describe sets. If the source
-- moved from pivot to z (which was absent), the new sources are distinct.
theorem source_nodup_after_replacement
    {old new : PairList V} {pivot z : V} {rest : List V}
    (oldnd : (src old).Nodup) (zabsent : z ∉ src old)
    (ho : (src old).Perm (pivot::rest))
    (hn : (src new).Perm (z::rest)) :
    (src new).Nodup := by
  have hnd := ho.nodup_iff.mp oldnd
  have hzr : z ∉ rest := by
    intro hz
    exact zabsent (ho.mem_iff.mpr (List.mem_cons.mpr (.inr hz)))
  exact hn.nodup_iff.mpr (List.nodup_cons.mpr ⟨hzr,(List.nodup_cons.mp hnd).2⟩)

-- Prepare a hole at a side leaf z. There is a matching to the intermediate
-- empty set with z as a destination. A is a first departing neighbour
-- outside that side branch. A->z costs at most two; for a hole outside Z,
-- the geometry guarantees d(x,A) <= d(x,z).
--
-- The result gives an explicit pivot, a matching with precisely the
-- source replacement, and the same destination multiset. It costs no
-- more than the old matching plus two INCLUDING the preparation move.
-- Stronger: when the pivot already belongs to Z, no increment at all.
theorem prepare (d : V → V → Nat)
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c ≤ d a b+d b c)
    (Z : V → Prop) (A z : V) (p : PairList V)
    (ha : A ∈ src p) (hz : z ∈ dst p)
    (hn : z ∉ src p) (oldnd : (src p).Nodup)
    (hAZ : ¬ Z A) (h2 : d A z ≤ 2)
    (hnear : ∀ x, ¬Z x → d x A ≤ d x z) :
    ∃ pivot rest q,
      (Z pivot ∨ pivot=A) ∧
      (src p).Perm (pivot::rest) ∧
      (src q).Perm (z::rest) ∧ (dst q).Perm (dst p) ∧
      (src q).Nodup ∧
      d pivot z+cost d q ≤ cost d p+2 ∧
      (Z pivot → d pivot z+cost d q ≤ cost d p) := by
  classical
  rcases pull_dst hz with ⟨x,r,hp⟩
  have hpc := cost_perm d hp
  have hps := hp.map Prod.fst
  have hpd := hp.map Prod.snd
  by_cases hx : Z x
  · let q : PairList V := (z,z)::r
    have ho : (src p).Perm (x::src r) := hps
    have hq : (src q).Perm (z::src r) := List.Perm.refl _
    have hc : d x z+cost d q = cost d p := by
      simp [q,cost,diag] at *
      omega
    exact ⟨x,src r,q,.inl hx,ho,hq,hpd.symm,
      source_nodup_after_replacement oldnd hn ho hq,by omega,by intro _; omega⟩
  · by_cases heq : x=A
    · subst x
      let q : PairList V := (z,z)::r
      have ho : (src p).Perm (A::src r) := hps
      have hq : (src q).Perm (z::src r) := List.Perm.refl _
      have hc : d A z+cost d q = cost d p := by
        simp [q,cost,diag] at *
        omega
      exact ⟨A,src r,q,.inr rfl,ho,hq,hpd.symm,
        source_nodup_after_replacement oldnd hn ho hq,by omega,by intro _; omega⟩
    · have hAr : A ∈ src r := by
        have hh : A ∈ x::src r := hps.mem_iff.mp ha
        rcases List.mem_cons.mp hh with hh|hh
        · exact False.elim (heq hh.symm)
        · exact hh
      rcases pull_src hAr with ⟨w,r',hr⟩
      have hp' : p.Perm ((x,z)::(A,w)::r') := hp.trans (List.Perm.cons _ hr)
      have hc := cost_perm d hp'
      let q : PairList V := (z,z)::(x,w)::r'
      have ho : (src p).Perm (A::x::src r') :=
        (hp'.map Prod.fst).trans (List.Perm.swap A x _)
      have hq : (src q).Perm (z::x::src r') := List.Perm.refl _
      have ht : (dst q).Perm (dst p) := (hp'.map Prod.snd).symm
      have htri := triangle x A w
      have hnr := hnear x hx
      have hcost : d A z+cost d q≤cost d p+2 := by
        simp [q,cost,diag] at *
        omega
      exact ⟨A,x::src r',q,.inr rfl,ho,hq,ht,
        source_nodup_after_replacement oldnd hn ho hq,hcost,by intro hZA; exact False.elim (hAZ hZA)⟩


-- Any common empty vertex may be fixed at zero matching cost and removed
-- from the nontrivial matching. Both endpoint multisets are preserved
-- up to removing that single common vertex.
theorem fix_common_remove (d : V → V → Nat)
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c ≤ d a b+d b c)
    (p : PairList V) (z : V)
    (hs : z ∈ src p) (ht : z ∈ dst p) :
    ∃ r, (src p).Perm (z::src r) ∧
      (dst p).Perm (z::dst r) ∧ cost d r≤cost d p := by
  classical
  rcases pull_src hs with ⟨y,r,hp⟩
  by_cases hz : y=z
  · subst y
    have hc := cost_perm d hp
    refine ⟨r,hp.map Prod.fst,hp.map Prod.snd,?_⟩
    simp [cost,diag] at hc
    omega
  · have hm : z ∈ dst r := by
      have hh : z∈y::dst r := (hp.map Prod.snd).mem_iff.mp ht
      rcases List.mem_cons.mp hh with heq|hh
      · exact False.elim (hz heq.symm)
      · exact hh
    rcases pull_dst hm with ⟨x,q,hq⟩
    have hp' := hp.trans (List.Perm.cons (z,y) hq)
    have hc := cost_perm d hp'
    refine ⟨(x,y)::q,hp'.map Prod.fst,?_,?_⟩
    · exact (hp'.map Prod.snd).trans (List.Perm.swap z y _)
    · have htri := triangle x z y
      simp only [cost] at *
      omega

-- A matching with distinct source and destination lists can be reduced
-- to pairs with disjoint source and destination sets. All common holes
-- are fixed and need no move. This justifies treating nonidentity
-- exchange endpoints as pairwise distinct.
theorem prune_common_aux (d : V → V → Nat)
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c ≤ d a b+d b c)
    (fuel : Nat) (p : PairList V) (hsize : p.length≤fuel)
    (hs : (src p).Nodup) (ht : (dst p).Nodup) :
    ∃ q : PairList V,
      (src q).Nodup ∧ (dst q).Nodup ∧
      (∀ x, x∈src q ↔ x∈src p ∧ x∉dst p) ∧
      (∀ x, x∈dst q ↔ x∈dst p ∧ x∉src p) ∧ cost d q≤cost d p := by
  classical
  induction fuel generalizing p with
  | zero =>
    have hp : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    exact ⟨[],hs,ht,by simp [src,dst],by simp [src,dst],by simp [cost]⟩
  | succ fuel ih =>
    by_cases hcommon : ∃ z, z∈src p ∧ z∈dst p
    · rcases hcommon with ⟨z,hz1,hz2⟩
      rcases fix_common_remove d diag triangle p z hz1 hz2 with ⟨r,hps,hpt,hcost⟩
      have hh := hps.length_eq
      simp [src] at hh
      have hlen : r.length≤fuel := by omega
      have hs' := List.nodup_cons.mp (hps.nodup_iff.mp hs)
      have ht' := List.nodup_cons.mp (hpt.nodup_iff.mp ht)
      rcases ih r hlen hs'.2 ht'.2 with ⟨q,hq1,hq2,hq3,hq4,hqcost⟩
      refine ⟨q,hq1,hq2,?_,?_,by omega⟩
      · intro x
        rw [hq3 x,hps.mem_iff,hpt.mem_iff]
        by_cases hx : x=z
        · subst x
          simp [hs'.1]
        · simp [List.mem_cons,hx]
      · intro x
        rw [hq4 x,hps.mem_iff,hpt.mem_iff]
        by_cases hx : x=z
        · subst x
          simp [ht'.1]
        · simp [List.mem_cons,hx]
    · refine ⟨p,hs,ht,?_,?_,Nat.le_refl _⟩
      · intro x
        constructor
        · intro hx
          exact ⟨hx,fun hy => hcommon ⟨x,hx,hy⟩⟩
        · exact And.left
      · intro x
        constructor
        · intro hx
          exact ⟨hx,fun hy => hcommon ⟨x,hy,hx⟩⟩
        · exact And.left

theorem prune_common (d : V → V → Nat)
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c ≤ d a b+d b c)
    (p : PairList V) (hs : (src p).Nodup) (ht : (dst p).Nodup) :
    ∃ q : PairList V,
      (src q).Nodup ∧ (dst q).Nodup ∧
      (∀ x, x∈src q ↔ x∈src p ∧ x∉dst p) ∧
      (∀ x, x∈dst q ↔ x∈dst p ∧ x∉src p) ∧ cost d q≤cost d p :=
  prune_common_aux d diag triangle p.length p (Nat.le_refl _) hs ht


def reverseMatch (p : PairList V) : PairList V := p.map Prod.swap

theorem reverse_src (p : PairList V) : src (reverseMatch p)=dst p := by
  induction p with
  | nil => rfl
  | cons e p ih => rcases e with ⟨a,b⟩; simp [src,dst,reverseMatch] at *

theorem reverse_dst (p : PairList V) : dst (reverseMatch p)=src p := by
  induction p with
  | nil => rfl
  | cons e p ih => rcases e with ⟨a,b⟩; simp [src,dst,reverseMatch] at *

theorem reverse_cost (d : V → V → Nat)
    (symm : ∀ a b, d a b=d b a) (p : PairList V) :
    cost d (reverseMatch p)=cost d p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rcases x with ⟨a,b⟩
    simp only [reverseMatch,List.map_cons,Prod.swap,cost] at *
    rw [symm b a,ih]

-- No preparation if z already has a hole; otherwise one selected
-- source is replaced by z, with the matching cost bound from prepare.
def sourceEdit (z : V) (p q : PairList V) (pivot : Option V) : Prop :=
  match pivot with
  | none => (src p).Perm (src q)
  | some x => ∃ rest, (src p).Perm (x::rest) ∧ (src q).Perm (z::rest)

def pivotFact (Z : V → Prop) (A z : V) (p : PairList V) (pivot : Option V) : Prop :=
  match pivot with
  | none => z∈src p
  | some x => z∉src p ∧ (Z x ∨ x=A)

def prepareFee (d : V → V → Nat) (z : V) (pivot : Option V) : Nat :=
  match pivot with
  | none => 0
  | some x => d x z

def surcharge (z : V) (p : PairList V) [DecidableEq V] : Nat :=
  if (src p).contains z then 0 else 2

theorem prepare_optional [DecidableEq V]
    (d : V → V → Nat) (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c ≤ d a b+d b c)
    (Z : V → Prop) (A z : V) (p : PairList V)
    (ha : A∈src p) (hz : z∈dst p)
    (hs : (src p).Nodup) (hAZ : ¬ Z A) (h2 : d A z≤2)
    (hnear : ∀ x, ¬ Z x → d x A≤d x z) :
    ∃ pivot q, sourceEdit z p q pivot ∧ pivotFact Z A z p pivot ∧
      z∈src q ∧ (src q).Nodup ∧ (dst q).Perm (dst p) ∧
      prepareFee d z pivot+cost d q≤cost d p+surcharge z p := by
  classical
  by_cases hp : z∈src p
  · refine ⟨none,p,List.Perm.refl _,hp,hp,hs,List.Perm.refl _,?_⟩
    simp [prepareFee,surcharge,List.contains_iff_mem.mpr hp]
  · rcases prepare d diag triangle Z A z p ha hz hp hs hAZ h2 hnear with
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
theorem replacement_matching [DecidableEq V]
    (d : V → V → Nat) (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (symm : ∀ a b, d a b=d b a)
    (Z : V → Prop) (A B z : V) (p q : PairList V)
    (ha : A∈src p) (hb : B∈src q)
    (hz : z∈dst p) (hm : (dst p).Perm (dst q))
    (hpnd : (src p).Nodup) (hqnd : (src q).Nodup)
    (haZ : ¬ Z A) (hbZ : ¬ Z B)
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
  rcases prepare_optional d diag triangle Z A z p ha hz hpnd haZ ha2 hnearA with
    ⟨pe,p',hse,hfe,hze,hpnd',hpe,hce⟩
  rcases prepare_optional d diag triangle Z B z q hb (hm.mem_iff.mp hz) hqnd hbZ hb2 hnearB with
    ⟨pf,q',hsf,hff,hzf,hqnd',hpf,hcf⟩
  have hmp : (dst p').Perm (src (reverseMatch q')) := by
    rw [reverse_src]
    exact hpe.trans (hm.trans hpf.symm)
  rcases compose d triangle p' (reverseMatch q') hmp with ⟨m,hms,hmt,hmc⟩
  rw [reverse_dst] at hmt
  rw [reverse_cost d symm] at hmc
  exact ⟨pe,pf,p',q',m,hse,hsf,hfe,hff,hze,hzf,hpnd',hqnd',hms,hmt,by omega⟩


def criticalCharge [DecidableEq V] (B : V) (pivot : Option V) : Nat :=
  if pivot = some B then 2 else 0

-- In the critical suffix argument only the external pivot B can cost
-- two extra steps. An internal pivot or a hole already at z is free in
-- the *combined* preparation-plus-matching accounting.
theorem prepare_critical [DecidableEq V]
    (d : V → V → Nat) (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c ≤ d a b+d b c)
    (Z : V → Prop) (B z : V) (p : PairList V)
    (hb : B∈src p) (hz : z∈dst p)
    (hs : (src p).Nodup) (hBZ : ¬ Z B) (h2 : d B z≤2)
    (hnear : ∀ x, ¬ Z x → d x B≤d x z) :
    ∃ pivot q, sourceEdit z p q pivot ∧ pivotFact Z B z p pivot ∧
      z∈src q ∧ (src q).Nodup ∧ (dst q).Perm (dst p) ∧
      prepareFee d z pivot+cost d q≤cost d p+criticalCharge B pivot := by
  classical
  by_cases hp : z∈src p
  · refine ⟨none,p,List.Perm.refl _,hp,hp,hs,List.Perm.refl _,?_⟩
    simp [prepareFee,criticalCharge]
  · rcases prepare d diag triangle Z B z p hb hz hp hs hBZ h2 hnear with
      ⟨x,rest,q,hx,ho,hn,ht,hnd,hcost,hzero⟩
    refine ⟨some x,q,⟨rest,ho,hn⟩,⟨hp,hx⟩,hn.mem_iff.mpr (by simp),hnd,ht,?_⟩
    by_cases heq : x=B
    · simpa [prepareFee,criticalCharge,heq] using hcost
    · have hZ := hx.resolve_right heq
      simpa [prepareFee,criticalCharge,heq] using hzero hZ

#print axioms prepare_critical
#print axioms compose
#print axioms replacement_matching
#print axioms prune_common
#print axioms prepare

end P2775Matching
