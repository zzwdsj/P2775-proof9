import StaticRankAudit
namespace StaticRankArray
open StaticRankAudit
variable {A : Type}

def allSums (w : A→Nat) (acc : Nat) : List A→List Nat
  | [] => [acc]
  | x::xs => acc::allSums w (acc+w x) xs

theorem sums_length (w : A→Nat) (acc : Nat) (xs : List A) :
    (allSums w acc xs).length=xs.length+1 := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [allSums,ih]

theorem sums_at (w : A→Nat) (acc : Nat) (xs : List A) (i : Nat) (hi : i≤xs.length) :
    (allSums w acc xs)[i]?=some (acc+weight w (xs.take i)) := by
  induction xs generalizing acc i with
  | nil => have z : i=0 := by simp at hi; omega
           subst i; rfl
  | cons x xs ih =>
    cases i with
    | zero => simp [allSums,weight]
    | succ i =>
      have hp : i≤xs.length := by simp at hi; omega
      simp only [allSums,List.getElem?_cons_succ,List.take_succ_cons,weight]
      rw [ih _ _ hp]
      congr 1
      omega

def rank (good : A→Bool) (xs : List A) (L : Nat) :=
  ((xs.take L).filter good).length

def window (good : A→Bool) (w : A→Nat) (xs : List A) (L R : Nat) : List Nat :=
  (allSums w (cached good w xs L)
    (scan good (R-rank good xs L) (xs.drop L)).1).drop (L-rank good xs L)

theorem rank_le (good : A→Bool) (xs : List A) (L : Nat) : rank good xs L≤L := by
  have h := List.length_filter_le good (xs.take L)
  rw [List.length_take] at h
  exact Nat.le_trans h (Nat.min_le_left _ _)

theorem accepted_length (good : A→Bool) (xs : List A) (L R : Nat)
    (hR : R≤(xs.filter good).length) :
    (scan good (R-rank good xs L) (xs.drop L)).1.length=R-rank good xs L := by
  rw [scan_value,List.length_take]
  have h := congrArg List.length (congrArg (fun ys : List A => ys.filter good) (List.take_append_drop L xs))
  simp only [List.filter_append,List.length_append] at h
  unfold rank
  rw [Nat.min_eq_left (by omega)]

theorem window_length (good : A→Bool) (w : A→Nat) (xs : List A) (L R : Nat)
    (hLR : L≤R) (hR : R≤(xs.filter good).length) :
    (window good w xs L R).length=R-L+1 := by
  have hr := rank_le good xs L
  unfold window
  rw [List.length_drop,sums_length,accepted_length good xs L R hR]
  omega

theorem window_at (good : A→Bool) (w : A→Nat) (xs : List A) (L R i : Nat)
    (hLi : L≤i) (hiR : i≤R) (hR : R≤(xs.filter good).length) :
    (window good w xs L R)[i-L]?=some (weight w ((xs.filter good).take i)) := by
  have hr := rank_le good xs L
  unfold window
  rw [List.getElem?_drop]
  have eq : L-rank good xs L+(i-L)=i-rank good xs L := by omega
  rw [eq,sums_at]
  · rw [scan_value,List.take_take,Nat.min_eq_left (by omega)]
    unfold rank
    rw [←scan_value]
    change some (windowValue good w xs L i) = _
    rw [window_value good w xs L i hLi]
  · rw [accepted_length good xs L R hR]; omega

-- Exact adjacent prefix differences recover the actual accepted rank item.
theorem prefix_step (w : A→Nat) (xs : List A) (i : Nat) (hi : i<xs.length) :
    weight w (xs.take (i+1))=weight w (xs.take i)+w xs[i] := by
  rw [List.take_succ,weight_append]
  simp [List.getElem?_eq_getElem hi,weight]

#print axioms window_length
#print axioms window_at
#print axioms prefix_step
end StaticRankArray

