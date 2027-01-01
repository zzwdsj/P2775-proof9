import CorridorLoops
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

inductive Phase where
  | small | medium | large | last
  deriving DecidableEq

def phaseBudget (n : Nat) : Phase → Nat
  | .small => n
  | .medium => 6*n
  | .large => 24*n
  | .last => infCost

def retryBudget (n b : Nat) :=
  if b=n then 6*n else if b=6*n ∨ b<24*n then 24*n else infCost

def rankRound (l h : Nat) : Phase → Nat
  | .small => 9-l-h
  | .medium => 8-l-h
  | .large => 7-l-h
  | .last => 4-h

inductive Retry (n : Nat) : Phase → Nat → Nat → Nat → Phase → Nat → Nat → Prop where
  | small {l h} : Retry n .small l h n .medium l h
  | medium {l h} : Retry n .medium l h (6*n) .large l h
  | low {l h b} : l<2 → 6*n+1≤b → b<24*n-n/2 →
      Retry n .large l h b .large (l+1) h
  | large {l h} : Retry n .large l h (24*n) .last l h
  | high {l h b} : h<3 → 24*n+1≤b → b<infCost-n/2 →
      Retry n .last l h b .last l (h+1)

variable {l h l' h' B : Nat} {s s' : Phase}

theorem Retry.step (q : Retry n s l h B s' l' h') (pos : 80≤n) (hi : 24*n<infCost)
    (lo : l≤2) (hh : h≤3) :
    B<infCost ∧ retryBudget n B=phaseBudget n s' ∧ l'≤2 ∧ h'≤3 ∧
    rankRound l' h' s'<rankRound l h s := by
  cases q <;> simp only [phaseBudget,retryBudget,rankRound,if_true,true_and,and_true] <;>
    repeat' first | omega | split
#print axioms Retry.step

inductive Rounds (n : Nat) : Phase → Nat → Nat → Nat → Prop where
  | finish {s l h} : Rounds n s l h 1
  | more {s l h b s' l' h' k} : Retry n s l h b s' l' h' → Rounds n s' l' h' k →
      Rounds n s l h (k+1)

theorem Rounds.bound (q : Rounds n s l h k) (pos : 80≤n) (hi : 24*n<infCost)
    (lo : l≤2) (hh : h≤3) : k≤rankRound l h s := by
  induction q with
  | @finish s => cases s <;> simp only [rankRound] <;> omega
  | more r _ ih =>
    obtain ⟨_,_,le,he,lt⟩ := r.step pos hi lo hh
    exact Nat.lt_of_le_of_lt (ih le he) lt
#print axioms Rounds.bound

theorem nine_rounds (q : Rounds n .small 0 0 k) (pos : 80≤n) (hi : n<1000) : k≤9 :=
  q.bound pos (by unfold infCost; omega) (by decide) (by decide)
#print axioms nine_rounds

def adaptBound (n trial last best : Nat) (high : Bool) :=
  let delta := if trial=0 then n else if trial=1 then 3*n/2 else 3*n
  max (max (if high then 24*n+1 else 6*n+1) (last+n/2)) (best+delta)

theorem adaptive_retry (best old : Nat) (high : Bool)
    (guard : if high then h<3 else l<2)
    (eq : B=adaptBound n (if high then h else l) old best high)
    (shrink : B<(if high then infCost else 24*n)-n/2) :
    (high=true ∧ Retry n .last l h B .last l (h+1)) ∨
    (high=false ∧ Retry n .large l h B .large (l+1) h) := by
  cases high
  · exact .inr ⟨rfl,.low guard (by rw [eq]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) shrink⟩
  · exact .inl ⟨rfl,.high guard (by rw [eq]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) shrink⟩
#print axioms adaptive_retry

def tighten (B : Nat) (rs : List Layer) (I : Prices) : Prices :=
  fun t c => I t c ∧ c+lower rs t-cut t≤B

theorem adaptive_iff (I : Prices) (le : n≤B) :
    Can (tighten B rs I) rs n ↔ Can I rs n := by
  constructor
  · rintro ⟨t,c,m,⟨h,_⟩,q,low⟩
    exact ⟨_,_,_,h,q,low⟩
  rintro ⟨t,c,m,h,q,low⟩
  exact ⟨_,_,_,⟨h,by have := q.lower_bound; omega⟩,q,low⟩
#print axioms adaptive_iff

end Scan
end P2775Temporal
