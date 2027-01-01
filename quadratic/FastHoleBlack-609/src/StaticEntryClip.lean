import StaticCapMerge
namespace StaticEntryClip

structure Entry where
  a : Nat
  l : Nat
  b : Nat
  fee : Int
  down : Bool
  deriving DecidableEq, Repr

def tri (l : Nat) : Int := (l*(l+1)/2 : Nat)
def offer (q : Entry) (a l b : Nat) : Option Int :=
  if q.a=a ∧ q.b=b ∧ (if q.down then l≤q.l else l=q.l) then
    some (q.fee+(if q.down then tri l else 0))
  else none

-- C++: for T entries, keep the largest allowed locked rank;
-- across capped keys the entire valid downward closure is unchanged.
def clip (M : Nat) (q : Entry) : Option Entry :=
  if q.a≤M then
    if q.down then some { q with l := min q.l (M-q.a) }
    else if q.a+q.l≤M then some q else none
  else none

theorem clipped_offer (M a l b : Nat) (q : Entry) (hc : a+l≤M) :
    (clip M q).bind (fun q=>offer q a l b)=offer q a l b := by
  unfold clip
  by_cases ha : q.a≤M
  · simp only [ha,if_true]
    cases hd : q.down
    · simp only [hd,Bool.false_eq_true,if_false]
      by_cases hq : q.a+q.l≤M
      · simp [hq]
      · have hn : ¬(q.a=a ∧ q.b=b ∧ l=q.l) := by omega
        simp [hq,offer,hd,hn]
    · simp only [hd,if_true,Option.some_bind,offer]
      by_cases hqa : q.a=a
      · have hl : l≤M-q.a := by omega
        have eq : l≤min q.l (M-a) ↔ l≤q.l := by omega
        simp [hqa,eq]
      · simp [hqa]
  · have hn : q.a≠a := by omega
    simp [ha,offer,hn]

def allOffers (xs : List Entry) (a l b : Nat) :=
  xs.filterMap (fun q=>offer q a l b)

theorem same_all_offers (M a l b : Nat) (xs : List Entry) (hc : a+l≤M) :
    allOffers (xs.filterMap (clip M)) a l b=allOffers xs a l b := by
  unfold allOffers
  rw [List.filterMap_filterMap]
  exact congrArg (fun f : Entry→Option Int => xs.filterMap f)
    (funext fun q=>clipped_offer M a l b q hc)

def answer (inf : Int) (xs : List Entry) (a l b : Nat) :=
  (allOffers xs a l b).foldl min inf

theorem exact_capped_E (inf : Int) (M a l b : Nat) (xs : List Entry) (hc : a+l≤M) :
    answer inf (xs.filterMap (clip M)) a l b=answer inf xs a l b := by
  unfold answer
  rw [same_all_offers _ _ _ _ _ hc]

-- Dense C++ T suffix-min postprocessing, independently verified.
def suffixMin (inf : Int) : List Int→List Int
  | [] => []
  | x::xs =>
      let ys := suffixMin inf xs
      min x (ys.headD inf)::ys

theorem suffixMin_head (inf : Int) (xs : List Int) :
    (suffixMin inf xs).headD inf = xs.foldr min inf := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change min x ((suffixMin inf xs).headD inf) = min x (xs.foldr min inf)
    rw [ih]

theorem suffixMin_length (inf : Int) (xs : List Int) :
    (suffixMin inf xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [suffixMin,ih]

theorem suffixMin_at (inf : Int) (xs : List Int) (j : Nat) (hj : j<xs.length) :
    (suffixMin inf xs)[j]?=some ((xs.drop j).foldr min inf) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      change some (min x ((suffixMin inf xs).headD inf)) = some (min x (xs.foldr min inf))
      rw [suffixMin_head]
    | succ j =>
      have hj' : j<xs.length := by simp at hj; omega
      simp [suffixMin,ih j hj']

def finalAt (inf : Int) (direct locked : List Int) (j : Nat) :=
  min (direct[j]?.getD inf) ((suffixMin inf locked)[j]?.getD inf+tri j)

theorem postprocess_exact (inf : Int) (direct locked : List Int) (j : Nat)
    (hj : j<locked.length) :
    finalAt inf direct locked j =
      min (direct[j]?.getD inf) ((locked.drop j).foldr min inf+tri j) := by
  unfold finalAt
  rw [suffixMin_at inf locked j hj]
  rfl

#print axioms clipped_offer
#print axioms same_all_offers
#print axioms exact_capped_E
#print axioms suffixMin_at
#print axioms postprocess_exact
end StaticEntryClip

