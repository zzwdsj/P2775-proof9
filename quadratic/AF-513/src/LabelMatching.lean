import ParkingGeometry
namespace P2775Temporal
open P2775Tree P2775Staged P2775Matching P2775Actual P2775Local P2775Trace

-- A complete matching of equally-sized snapshots can fix every
-- common vacant vertex, at no increase in cost. This makes a task
-- required in two neighbouring epochs keep the SAME hole label.
theorem fix_all_common_aux (d : Nat→Nat→Nat)
    (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z≤d x y+d y z)
    (n : Nat) (p : PairList Nat) (len : p.length≤n)
    (hs : (src p).Nodup) (ht : (dst p).Nodup) :
    ∃ q, (src q).Perm (src p) ∧ (dst q).Perm (dst p) ∧
      cost d q≤cost d p ∧ ∀ x, x∈src p → x∈dst p → (x,x)∈q := by
  classical
  induction n generalizing p with
  | zero =>
    have h : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    exact ⟨[],.refl _,.refl _,by simp [cost],by simp [src]⟩
  | succ n ih =>
    by_cases h : ∃ x, x∈src p ∧ x∈dst p
    · rcases h with ⟨x,hx1,hx2⟩
      rcases fix_common_remove d diag tri p x hx1 hx2 with ⟨r,hps,hpt,hcost⟩
      have hl := hps.length_eq
      simp [src] at hl
      have hs' := List.nodup_cons.mp (hps.nodup_iff.mp hs)
      have ht' := List.nodup_cons.mp (hpt.nodup_iff.mp ht)
      rcases ih r (by omega) hs'.2 ht'.2 with ⟨q,hqs,hqt,hqc,hcommon⟩
      refine ⟨(x,x)::q,(List.Perm.cons x hqs).trans hps.symm,
        (List.Perm.cons x hqt).trans hpt.symm,?_,?_⟩
      · simp [cost,diag]; omega
      · intro y hy1 hy2
        by_cases eq : y=x
        · exact List.mem_cons.mpr (.inl (by rw [eq]))
        · have h1 := List.mem_cons.mp (hps.mem_iff.mp hy1)
          have h2 := List.mem_cons.mp (hpt.mem_iff.mp hy2)
          exact List.mem_cons.mpr (.inr (hcommon y (h1.resolve_left eq) (h2.resolve_left eq)))
    · exact ⟨p,.refl _,.refl _,by omega,fun x hx1 hx2=>False.elim (h ⟨x,hx1,hx2⟩)⟩

theorem fix_all_common (d : Nat→Nat→Nat)
    (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z≤d x y+d y z)
    (p : PairList Nat) (hs : (src p).Nodup) (ht : (dst p).Nodup) :
    ∃ q, (src q).Perm (src p) ∧ (dst q).Perm (dst p) ∧
      cost d q≤cost d p ∧ ∀ x, x∈src p → x∈dst p → (x,x)∈q :=
  fix_all_common_aux d diag tri p.length p (by omega) hs ht

theorem align_source (p : PairList Nat) (xs : List Nat) (hs : (src p).Perm xs) :
    ∃ q, p.Perm q ∧ src q=xs := by
  induction xs generalizing p with
  | nil =>
    have h := hs.length_eq
    simp [src] at h
    have hp := h
    subst p
    exact ⟨[],.refl _,rfl⟩
  | cons x xs ih =>
    have hx : x∈src p := hs.mem_iff.mpr (by simp)
    rcases pull_src hx with ⟨y,r,hp⟩
    have h := (hp.map Prod.fst).symm.trans hs
    change (x::src r).Perm (x::xs) at h
    rcases ih r h.cons_inv with ⟨q,hq,he⟩
    exact ⟨(x,y)::q,hp.trans (List.Perm.cons _ hq),by change x::src q=x::xs; rw [he]⟩

def LabelCost (d : Nat→Nat→Nat) : List Nat→List Nat→Nat
  | x::xs,y::ys => d x y+LabelCost d xs ys
  | _,_ => 0

theorem matching_cost_label (d : Nat→Nat→Nat) (p : PairList Nat) :
    LabelCost d (src p) (dst p)=cost d p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨x,y⟩
    change d x y+LabelCost d (src p) (dst p)=d x y+cost d p
    rw [ih]

theorem nodup_index_unique (xs : List Nat) (nd : xs.Nodup) (i j : Nat)
    (hi : i<xs.length) (hj : j<xs.length) (eq : xs.getD i 0=xs.getD j 0) : i=j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    cases i <;> cases j
    · rfl
    · simp only [List.getD_cons_zero,List.getD_cons_succ] at eq
      exact False.elim (hnd.1 (eq.symm ▸ getD_mem xs _ 0 (by simp at hj; omega)))
    · simp only [List.getD_cons_zero,List.getD_cons_succ] at eq
      exact False.elim (hnd.1 (eq ▸ getD_mem xs _ 0 (by simp at hi; omega)))
    · simp only [List.getD_cons_succ] at eq
      have hh := ih hnd.2 _ _ (by simp at hi; omega) (by simp at hj; omega) eq
      omega

theorem getD_src_pair (p : PairList Nat) (i : Nat) (hi : i<p.length) :
    (src p).getD i 0=(p.getD i (0,0)).1 := by
  induction p generalizing i with
  | nil => simp at hi
  | cons e p ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [src,List.map_cons,List.getD_cons_succ]
      exact ih i (by simp at hi; omega)

theorem getD_dst_pair (p : PairList Nat) (i : Nat) (hi : i<p.length) :
    (dst p).getD i 0=(p.getD i (0,0)).2 := by
  induction p generalizing i with
  | nil => simp at hi
  | cons e p ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [dst,List.map_cons,List.getD_cons_succ]
      exact ih i (by simp at hi; omega)

theorem mem_pair_index {p : PairList Nat} {e : Pair} (he : e∈p) :
    ∃ i, i<p.length ∧ p.getD i (0,0)=e := by
  induction p with
  | nil => contradiction
  | cons x p ih =>
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨0,by simp,rfl⟩
    · rcases ih he with ⟨i,hi,h⟩
      exact ⟨i+1,by simp; omega,h⟩

-- A complete snapshot-to-snapshot labelling transition, derived from
-- actual obstacle transport. The source order is retained as the
-- persistent label index. Any vertex vacant in both snapshots keeps
-- its label identity, rather than arbitrarily swapping holes.
theorem labelled_transition
    (diag : ∀ x, d x x=0) (triangle : ∀ x y z, d x z≤d x y+d y z)
    {o c s t} (h : Counted d avoid adj o c s t)
    (xs : List Nat) (nd : xs.Nodup) (hxs : holeSet xs=s.holes) :
    ∃ ys, ys.Nodup ∧ ys.length=xs.length ∧ holeSet ys=t.holes ∧ LabelCost d xs ys≤o ∧
      (∀ i, i<xs.length → (xs.getD i 0)∈ys → xs.getD i 0=ys.getD i 0) := by
  rcases matching_of_plan diag triangle h xs nd hxs with
    ⟨ys,p,hyn,hys,hps,hpt,hpc⟩
  rcases fix_all_common d diag triangle p (hps.nodup_iff.mpr nd) (hpt.nodup_iff.mpr hyn) with
    ⟨q,hqs,hqt,hqc,hcommon⟩
  rcases align_source q xs (hqs.trans hps) with ⟨r,hr,hsrc⟩
  have hdst := (hr.map Prod.snd).symm.trans (hqt.trans hpt)
  have hrn := hdst.nodup_iff.mpr hyn
  have hrc : cost d r≤cost d p := by rw [←cost_perm d hr]; exact hqc
  refine ⟨dst r,hrn,?_,(holeSet_perm hdst).trans hys,?_,?_⟩
  · rw [←hsrc]; simp [src,dst]
  · rw [←hsrc,matching_cost_label]; omega
  · intro i hi hmem
    let x := xs.getD i 0
    have h1 : x∈src p := hps.mem_iff.mpr (getD_mem xs i 0 hi)
    have h2 : x∈dst p := hpt.mem_iff.mpr (hdst.mem_iff.mp hmem)
    have hpair := hr.mem_iff.mp (hcommon x h1 h2)
    rcases mem_pair_index hpair with ⟨j,hj,hje⟩
    have hir : i<r.length := by rw [←hsrc] at hi; simpa [src] using hi
    have hxj : (src r).getD j 0=x := by rw [getD_src_pair _ _ hj,hje]
    have hxi : (src r).getD i 0=x := by rw [hsrc]
    have heq := nodup_index_unique (src r) (by rw [hsrc]; exact nd) i j
      (by simp [src]; exact hir) (by simp [src]; exact hj) (hxi.trans hxj.symm)
    subst j
    rw [getD_dst_pair _ _ hir,hje]

#print axioms fix_all_common
#print axioms labelled_transition
end P2775Temporal
