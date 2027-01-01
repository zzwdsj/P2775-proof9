import LabelHistory
namespace P2775Temporal
open P2775Tree P2775Staged P2775Matching

def segmentCost (d : Nat→Nat→Nat) (pos : Nat→Nat) (a : Nat) : Nat→Nat
  | 0 => 0
  | m+1 => d (pos a) (pos (a+1))+segmentCost d pos (a+1) m

theorem segment_append (d : Nat→Nat→Nat) (pos : Nat→Nat) (a m n : Nat) :
    segmentCost d pos a (m+n)=segmentCost d pos a m+segmentCost d pos (a+m) n := by
  induction m generalizing a with
  | zero => simp [segmentCost]
  | succ m ih =>
    have he : m+1+n=m+n+1 := by omega
    rw [he]
    simp only [segmentCost]
    rw [ih (a+1)]
    have he' : a+(m+1)=a+1+m := by omega
    rw [he']; omega

theorem segment_triangle (d : Nat→Nat→Nat)
    (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z≤d x y+d y z)
    (pos : Nat→Nat) (a m : Nat) :
    d (pos a) (pos (a+m))≤segmentCost d pos a m := by
  induction m generalizing a with
  | zero => simp [segmentCost,diag]
  | succ m ih =>
    have h := tri (pos a) (pos (a+1)) (pos (a+1+m))
    have hh := ih (a+1)
    have he : a+(m+1)=a+1+m := by omega
    rw [he]; simp only [segmentCost]; omega

def serviceCost (d : Nat→Nat→Nat) (pos : Nat→Nat) (a : Nat) : List Nat→Nat
  | [] => 0
  | t::ts => d (pos a) (pos t)+serviceCost d pos t ts

theorem service_cost_bound (d : Nat→Nat→Nat)
    (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z≤d x y+d y z)
    (pos : Nat→Nat) (a n : Nat) (times : List Nat)
    (ha : a≤n) (order : times.Pairwise (·≤·))
    (bounds : ∀ t∈times, a≤t ∧ t≤n) :
    serviceCost d pos a times≤segmentCost d pos a (n-a) := by
  induction times generalizing a with
  | nil => simp [serviceCost]
  | cons t ts ih =>
    have h := bounds t (by simp)
    have horder := List.pairwise_cons.mp order
    have ht := ih t h.2 horder.2 (fun u hu=>⟨horder.1 u hu,(bounds u (by simp [hu])).2⟩)
    have hp := segment_triangle d diag tri pos a (t-a)
    have he : a+(t-a)=t := by omega
    rw [he] at hp
    have sum : n-a=(t-a)+(n-t) := by omega
    rw [sum,segment_append,he]
    simp only [serviceCost]; omega

def sumN (n : Nat) (f : Nat→Nat) : Nat :=
  match n with
  | 0 => 0
  | n+1 => sumN n f+f n

theorem sumN_congr {n : Nat} {f g : Nat→Nat}
    (h : ∀ i, i<n → f i=g i) : sumN n f=sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem sumN_mono {n : Nat} {f g : Nat→Nat}
    (h : ∀ i, i<n → f i≤g i) : sumN n f≤sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h1 := ih (fun i hi=>h i (by omega))
    have h2 := h n (by omega)
    simp [sumN]; omega

theorem sumN_add (n : Nat) (f g : Nat→Nat) :
    sumN n (fun i=>f i+g i)=sumN n f+sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN,ih]; omega

theorem sumN_zero (n : Nat) : sumN n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN,ih]

theorem sumN_shift (n : Nat) (f : Nat→Nat) :
    sumN (n+1) f=f 0+sumN n (fun i=>f (i+1)) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN] at ih ⊢; omega

theorem sumN_swap (n m : Nat) (f : Nat→Nat→Nat) :
    sumN n (fun i=>sumN m (fun j=>f i j))=sumN m (fun j=>sumN n (fun i=>f i j)) := by
  induction n with
  | zero => simp only [sumN]; rw [sumN_zero]
  | succ n ih =>
    rw [sumN,ih]
    have eq : (fun j=>sumN (n+1) (fun i=>f i j))=
      (fun j=>sumN n (fun i=>f i j)+f n j) := by funext j; rfl
    rw [eq,sumN_add]

theorem segment_sum (d : Nat→Nat→Nat) (pos : Nat→Nat) (a n : Nat) :
    segmentCost d pos a n=sumN n (fun i=>d (pos (a+i)) (pos (a+i+1))) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [sumN_shift]
    simp only [segmentCost,Nat.add_zero]
    rw [ih]
    congr 1
    apply sumN_congr
    intro i hi
    have eq1 : a+1+i=a+(i+1) := by omega
    have eq2 : a+1+i+1=a+(i+1)+1 := by omega
    rw [eq1]

theorem label_cost_sum (d : Nat→Nat→Nat) (xs ys : List Nat) (len : xs.length=ys.length) :
    LabelCost d xs ys=sumN xs.length (fun i=>d (xs.getD i 0) (ys.getD i 0)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have len' : xs.length=ys.length := by simp at len; omega
      simp only [LabelCost,List.length_cons,sumN_shift,List.getD_cons_zero,List.getD_cons_succ]
      rw [ih ys len']

-- The sum of all service costs, one compressed sequence per original
-- hole label, never exceeds the total real obstacle transport budget.
theorem total_service_bound {d : Nat→Nat→Nat} {n N} (H : History d n N)
    (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z≤d x y+d y z)
    (obstacle : Nat→Nat)
    (transport : ∀ k, k<n → LabelCost d (H.pos k) (H.pos (k+1))≤obstacle k)
    (times : Nat→List Nat)
    (order : ∀ i, i<N → (times i).Pairwise (·≤·))
    (bounds : ∀ i, i<N → ∀ t∈times i, t≤n) :
    sumN N (fun i=>serviceCost d (fun k=>H.at k i) 0 (times i))≤sumN n obstacle := by
  apply Nat.le_trans (m:=sumN N (fun i=>segmentCost d (fun k=>H.at k i) 0 n))
  · apply sumN_mono
    intro i hi
    have h := service_cost_bound d diag tri (fun k=>H.at k i) 0 n (times i) (by omega)
      (order i hi) (fun t ht=>⟨by omega,bounds i hi t ht⟩)
    simpa using h
  · have eq : sumN N (fun i=>segmentCost d (fun k=>H.at k i) 0 n)=
        sumN N (fun i=>sumN n (fun k=>d (H.at k i) (H.at (k+1) i))) := by
      apply sumN_congr
      intro i hi
      simpa using segment_sum d (fun k=>H.at k i) 0 n
    rw [eq,sumN_swap]
    apply sumN_mono
    intro k hk
    have h := label_cost_sum d (H.pos k) (H.pos (k+1))
      (by rw [H.size k (by omega),H.size (k+1) (by omega)])
    rw [H.size k (by omega)] at h
    change LabelCost d (H.pos k) (H.pos (k+1))=
      sumN N (fun i=>d (H.at k i) (H.at (k+1) i)) at h
    rw [←h]
    exact transport k hk

#print axioms service_cost_bound
#print axioms total_service_bound
end P2775Temporal
