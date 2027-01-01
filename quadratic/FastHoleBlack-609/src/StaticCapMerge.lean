import StaticPoolBounds
namespace StaticCapMerge
open StaticRankAudit

-- Exact ordered merging, with a requested number of emitted entries.
def headMerge (n : Nat) (xs ys : List Nat) : List Nat :=
  match n, xs, ys with
  | 0, _, _ => []
  | k+1, [], y => y.take (k+1)
  | k+1, x, [] => x.take (k+1)
  | k+1, x::xs, y::ys =>
      if x≤y then x::headMerge k xs (y::ys)
      else y::headMerge k (x::xs) ys

-- Equal keys can use the old-first rule; sortedness isn't needed to
-- prove that computing a head never reads beyond that many input items.
theorem merge_clip (n cx cy : Nat) (xs ys : List Nat)
    (hx : n≤cx) (hy : n≤cy) :
    headMerge n (xs.take cx) (ys.take cy)=headMerge n xs ys := by
  induction n generalizing cx cy xs ys with
  | zero => rfl
  | succ k ih =>
    cases cx with
    | zero => omega
    | succ cx =>
      cases cy with
      | zero => omega
      | succ cy =>
        cases xs with
        | nil =>
          cases ys with
          | nil => simp [headMerge]
          | cons y ys =>
            simp [headMerge,List.take_take,Nat.min_eq_left (by omega : k≤cy)]
        | cons x xs =>
          cases ys with
          | nil =>
            simp [headMerge,List.take_take,Nat.min_eq_left (by omega : k≤cx)]
          | cons y ys =>
            by_cases h : x≤y
            · simp only [List.take_succ_cons,headMerge,h,if_true]
              have q := ih cx (cy+1) xs (y::ys) (by omega) (by omega)
              rw [List.take_succ_cons] at q
              rw [q]
            · simp only [List.take_succ_cons,headMerge,h,if_false]
              have q := ih (cx+1) cy (x::xs) ys (by omega) (by omega)
              rw [List.take_succ_cons] at q
              rw [q]

theorem merge_take (n N : Nat) (xs ys : List Nat) (h : n≤N) :
    headMerge n xs ys=(headMerge N xs ys).take n := by
  induction n generalizing N xs ys with
  | zero => rfl
  | succ n ih =>
    cases N with
    | zero => omega
    | succ N =>
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [headMerge]
        | cons y ys =>
          simp [headMerge,List.take_take,Nat.min_eq_left (by omega : n≤N)]
      | cons x xs =>
        cases ys with
        | nil => simp [headMerge,List.take_take,Nat.min_eq_left (by omega : n≤N)]
        | cons y ys =>
          by_cases hxy : x≤y
          · simp only [headMerge,hxy,if_true,List.take_succ_cons]
            exact congrArg (List.cons x) (ih N xs (y::ys) (by omega))
          · simp only [headMerge,hxy,if_false,List.take_succ_cons]
            exact congrArg (List.cons y) (ih N (x::xs) ys (by omega))

-- At most two payments consumed from any pool before its head of M is needed.
theorem consume_clip {A : Type} (xs : List A) (M need : Nat) (h : need≤2) :
    ((xs.take (M+2)).drop need).take M=(xs.drop need).take M := by
  rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]

theorem consume_possible {A : Type} (xs : List A) (M need : Nat) (h : need≤2) :
    need≤(xs.take (M+2)).length ↔ need≤xs.length := by
  rw [List.length_take]
  omega

theorem consume_price {A : Type} (w : A→Nat) (xs : List A) (M need : Nat) (h : need≤2) :
    weight w ((xs.take (M+2)).take need)=weight w (xs.take need) := by
  rw [List.take_take,Nat.min_eq_left (by omega)]

-- Combining two such pools after paying at most two from each retains
-- exactly the first M of the original untruncated merge.
theorem paid_merge (xs ys : List Nat) (M nx ny : Nat) (hx : nx≤2) (hy : ny≤2) :
    headMerge M ((xs.take (M+2)).drop nx) ((ys.take (M+2)).drop ny)
      =headMerge M (xs.drop nx) (ys.drop ny) := by
  have a := merge_clip M M M ((xs.take (M+2)).drop nx) ((ys.take (M+2)).drop ny) (by omega) (by omega)
  rw [←a,consume_clip xs M nx hx,consume_clip ys M ny hy,merge_clip _ _ _ _ _ (by omega) (by omega)]

#print axioms merge_clip
#print axioms merge_take
#print axioms consume_clip
#print axioms consume_possible
#print axioms consume_price
#print axioms paid_merge
end StaticCapMerge

