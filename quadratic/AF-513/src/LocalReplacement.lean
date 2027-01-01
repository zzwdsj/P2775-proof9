import StagedMatching
namespace P2775Local
open P2775Matching P2775Staged

def holeSet (xs : List Nat) : Holes := fun x => xs.contains x

theorem holeSet_perm {xs ys : List Nat} (h : xs.Perm ys) :
    holeSet xs = holeSet ys := by
  funext x
  rw [Bool.eq_iff_iff]
  simpa only [holeSet,List.contains_iff_mem] using h.mem_iff (a:=x)

theorem holeSet_true (xs : List Nat) (x : Nat) :
    holeSet xs x=true ↔ x∈xs := List.contains_iff_mem

theorem holeSet_false (xs : List Nat) (x : Nat) :
    holeSet xs x=false ↔ x∉xs := by
  cases h : holeSet xs x
  · simp [←holeSet_true xs x,h]
  · simp [←holeSet_true xs x,h]

theorem keep_preparation {Z : Nat→Prop} {A z x : Nat} {p q : PairList Nat} {pivot : Option Nat}
    (he : sourceEdit z p q pivot) (hf : pivotFact Z A z p pivot)
    (hx : x∈src p) (hnZ : ¬Z x) (hnA : x≠A) : x∈src q := by
  cases pivot with
  | none => exact (show (src p).Perm (src q) from he).mem_iff.mp hx
  | some u =>
    rcases he with ⟨r,hp,hq⟩
    rcases hf with ⟨hz,hu⟩
    have ne : x≠u := by
      intro eq
      subst x
      rcases hu with hu|hu
      · exact hnZ hu
      · exact hnA hu
    have hxr := (hp.mem_iff.mp hx)
    rcases List.mem_cons.mp hxr with h|h
    · exact False.elim (ne h)
    · exact hq.mem_iff.mpr (List.mem_cons.mpr (.inr h))

theorem edit_shift {Z : Nat→Prop} {A z x : Nat} {p q : PairList Nat}
    (he : sourceEdit z p q (some x)) (hf : pivotFact Z A z p (some x))
    (nd : (src p).Nodup) :
    x≠z ∧ holeSet (src p) x=true ∧ holeSet (src p) z=false ∧
    shift (holeSet (src p)) (x,z)=holeSet (src q) := by
  rcases he with ⟨rest,hp,hq⟩
  rcases hf with ⟨hnz,hpat⟩
  have hx : x∈src p := hp.mem_iff.mpr (by simp)
  have hne : x≠z := by intro heq; exact hnz (heq ▸ hx)
  have hxrest : x∉rest := (List.nodup_cons.mp (hp.nodup_iff.mp nd)).1
  have hzrest : z∉rest := fun h => hnz (hp.mem_iff.mpr (List.mem_cons.mpr (.inr h)))
  refine ⟨hne,(holeSet_true _ _).mpr hx,(holeSet_false _ _).mpr hnz,?_⟩
  rw [holeSet_perm hp,holeSet_perm hq]
  funext y
  by_cases h1 : y=x
  · subst y
    have h : x∉z::rest := by simp [hne,hxrest]
    simp [shift,(holeSet_false _ _).mpr h]
  · by_cases h2 : y=z
    · subst y
      have h : z∈z::rest := by simp
      simp [shift,Ne.symm hne,(holeSet_true _ _).mpr h]
    · simp [shift,holeSet,List.contains_cons,h1,h2]

theorem shift_undo (a : Holes) {x z : Nat} (hx : a x=true) (hz : a z=false) (hne : x≠z) :
    shift (shift a (x,z)) (z,x)=a := by
  funext y
  by_cases h1 : y=x <;> by_cases h2 : y=z <;> simp_all [shift]

variable {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}

-- Realize the single preparation exchange while the robot is fixed.
theorem prepare_action {Z : Nat→Prop} {A z r : Nat} {p q : PairList Nat} {pivot : Option Nat}
    (he : sourceEdit z p q pivot) (hf : pivotFact Z A z p pivot)
    (nd : (src p).Nodup)
    (access : ∀ x, (Z x ∨ x=A) → x≠r ∧ z≠r ∧ avoid r x z) :
    Plan d avoid adj (prepareFee d z pivot) ⟨r,holeSet (src p)⟩ ⟨r,holeSet (src q)⟩ := by
  cases pivot with
  | none =>
    have eq := holeSet_perm (show (src p).Perm (src q) from he)
    rw [eq]
    exact Plan.nil _
  | some x =>
    rcases edit_shift he hf nd with ⟨hne,hx,hz,eq⟩
    have ha := access x hf.2
    have h := Plan.exchange (d:=d) (adj:=adj) hne ha.1 ha.2.1 hx hz ha.2.2 (Plan.nil ⟨r,shift (holeSet (src p)) (x,z)⟩)
    rw [eq] at h
    exact h

-- At the exit, perform the inverse preparation, with the same metric
-- charge by symmetry.
theorem restore_action {Z : Nat→Prop} {B z r : Nat} {p q : PairList Nat} {pivot : Option Nat}
    (he : sourceEdit z p q pivot) (hf : pivotFact Z B z p pivot)
    (nd : (src p).Nodup) (symm : ∀ a b, d a b=d b a)
    (access : ∀ x, (Z x ∨ x=B) → x≠r ∧ z≠r ∧ avoid r z x) :
    Plan d avoid adj (prepareFee d z pivot) ⟨r,holeSet (src q)⟩ ⟨r,holeSet (src p)⟩ := by
  cases pivot with
  | none =>
    have eq := holeSet_perm (show (src p).Perm (src q) from he)
    rw [eq]
    exact Plan.nil _
  | some x =>
    rcases edit_shift he hf nd with ⟨hne,hx,hz,eq⟩
    have ha := access x hf.2
    have hnewz : holeSet (src q) z=true := by rw [←eq]; simp [shift,Ne.symm hne]
    have hnewx : holeSet (src q) x=false := by rw [←eq]; simp [shift]
    have eq' : shift (holeSet (src q)) (z,x)=holeSet (src p) := by
      rw [←eq]; exact shift_undo _ hx hz hne
    have h := Plan.exchange (d:=d) (adj:=adj) (Ne.symm hne) ha.2.1 ha.1 hnewz hnewx ha.2.2
      (Plan.nil ⟨r,shift (holeSet (src q)) (z,x)⟩)
    rw [eq',symm z x] at h
    exact h

-- Combined local replacement: given the two matchings from the
-- original entry/exit to an intermediate old configuration with z free,
-- build a legal replacement with identical entry/exit configurations.
-- The total new cost is <= old matching costs +4 robot steps + two
-- surcharges (each 0 or 2). The original loop robot cost is separate.
theorem full_local_replacement
    (diag : ∀ a, d a a=0)
    (triangle : ∀ a b c, d a c≤d a b+d b c)
    (symm : ∀ a b, d a b=d b a)
    (P Z : Nat→Prop) (p0 v z q0 A B : Nat) (p q : PairList Nat)
    (geo : Geometry P Z p0 z q0 avoid)
    (ha : A∈src p) (hb : B∈src q)
    (hz : z∈dst p) (hm : (dst p).Perm (dst q))
    (hpnd : (src p).Nodup) (hqnd : (src q).Nodup)
    (haZ : ¬Z A) (hbZ : ¬Z B)
    (ha2 : d A z≤2) (hb2 : d B z≤2)
    (hnearA : ∀ x, ¬Z x → d x A≤d x z)
    (hnearB : ∀ x, ¬Z x → d x B≤d x z)
    (entryP : p0∈src p) (entryV : v∈src p)
    (exitQ : q0∈src q) (exitV : v∈src q)
    (hnv : ¬Z v) (hpA : p0≠A) (hvA : v≠A)
    (hqB : q0≠B) (hvB : v≠B)
    (adj1 : adj p0 v) (adj2 : adj v z) (adj3 : adj z v) (adj4 : adj v q0)
    (entryAccess : ∀ x, (Z x∨x=A) → x≠p0 ∧ z≠p0 ∧ avoid p0 x z)
    (exitAccess : ∀ x, (Z x∨x=B) → x≠q0 ∧ z≠q0 ∧ avoid q0 z x) :
    ∃ k, Plan d avoid adj k ⟨p0,holeSet (src p)⟩ ⟨q0,holeSet (src q)⟩ ∧
      k ≤ cost d p+cost d q+4+surcharge z p+surcharge z q := by
  rcases replacement_matching d diag triangle symm Z A B z p q ha hb hz hm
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
  have eP : a p0=true := (holeSet_true _ _).2
    (keep_preparation hse hfe entryP (geo.apart _ geo.pP) hpA)
  have eV : a v=true := (holeSet_true _ _).2 (keep_preparation hse hfe entryV hnv hvA)
  have eZ : a z=true := (holeSet_true _ _).2 hze
  have fQ : b q0=true := (holeSet_true _ _).2
    (keep_preparation hsf hff exitQ geo.qNotZ hqB)
  have fV : b v=true := (holeSet_true _ _).2 (keep_preparation hsf hff exitV hnv hvB)
  have fZ : b z=true := (holeSet_true _ _).2 hzf
  have mid := local_staged_execution (d:=d) P Z a b m' p0 v z q0 geo well ds dt
    adj1 adj2 adj3 adj4 eP eV eZ fV fZ fQ
  have pre := prepare_action (d:=d) (adj:=adj) hse hfe hpnd entryAccess
  have post := restore_action (d:=d) (adj:=adj) hsf hff hqnd symm exitAccess
  exact ⟨_,(pre.append mid).append post,by omega⟩

-- Critical loop: when B is the equal-depth incoming-side endpoint,
-- either keep exact restoration with no exit surcharge, or omit its
-- two-step cost and leave precisely the one-hole discrepancy.
theorem critical_local_replacement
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
    (entryP : p0∈src p) (entryV : v∈src p)
    (exitQ : q0∈src q) (exitV : v∈src q)
    (hnv : ¬Z v) (hpA : p0≠A) (hvA : v≠A)
    (hqB : q0≠B) (hvB : v≠B)
    (adj1 : adj p0 v) (adj2 : adj v z) (adj3 : adj z v) (adj4 : adj v q0)
    (entryAccess : ∀ x, (Z x∨x=A) → x≠p0 ∧ z≠p0 ∧ avoid p0 x z)
    (exitAccess : ∀ x, (Z x∨x=B) → x≠q0 ∧ z≠q0 ∧ avoid q0 z x) :
    (∃ k, Plan d avoid adj k ⟨p0,holeSet (src p)⟩ ⟨q0,holeSet (src q)⟩ ∧
        k ≤ cost d p+cost d q+4+surcharge z p) ∨
    (∃ k, Plan d avoid adj k ⟨p0,holeSet (src p)⟩
        ⟨q0,shift (holeSet (src q)) (B,z)⟩ ∧
        k ≤ cost d p+cost d q+4+surcharge z p ∧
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
  have eP : a p0=true := (holeSet_true _ _).2
    (keep_preparation hse hfe entryP (geo.apart _ geo.pP) hpA)
  have eV : a v=true := (holeSet_true _ _).2 (keep_preparation hse hfe entryV hnv hvA)
  have eZ : a z=true := (holeSet_true _ _).2 hze
  have fQ : b q0=true := (holeSet_true _ _).2
    (keep_preparation hsf hff exitQ geo.qNotZ hqB)
  have fV : b v=true := (holeSet_true _ _).2 (keep_preparation hsf hff exitV hnv hvB)
  have fZ : b z=true := (holeSet_true _ _).2 hzf
  have mid := local_staged_execution (d:=d) P Z a b m' p0 v z q0 geo well ds dt
    adj1 adj2 adj3 adj4 eP eV eZ fV fZ fQ
  have pre := prepare_action (d:=d) (adj:=adj) hse hfe hpnd entryAccess
  by_cases hB : pf = some B
  · subst pf
    have heq := edit_shift hsf hff hqnd
    have hplan := pre.append mid
    change Plan d avoid adj _ _ ⟨q0,holeSet (src q')⟩ at hplan
    rw [←heq.2.2.2] at hplan
    have hqcost : cost d q'≤cost d q := by
      simp [prepareFee,criticalCharge,hb2] at hcf; omega
    exact .inr ⟨_,hplan,by omega,heq.2.1,heq.2.2.1⟩
  · have post := restore_action (d:=d) (adj:=adj) hsf hff hqnd symm exitAccess
    have hqcost : prepareFee d z pf+cost d q'≤cost d q := by
      simpa [criticalCharge,hB] using hcf
    exact .inl ⟨_,(pre.append mid).append post,by omega⟩


#print axioms critical_local_replacement
#print axioms full_local_replacement
end P2775Local
