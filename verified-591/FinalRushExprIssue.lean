import DotRushCombined
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}

-- P classifies complete source fragments, not arbitrary test outcomes.
inductive Checked (P : Log → Prop) (M H D B : Nat) : Code → Prop where
  | empty : Checked P M H D B []
  | block {es} : P es → Checked P M H D B (notes es)
  | put (x : Item) : RushRearSafe.Covers (OfferStep M H D) (offer M H B x) →
      Checked P M H D B (offer M H B x)
  | cat {p q} : Checked P M H D B p → Checked P M H D B q → Checked P M H D B (p++q)

variable {P : Log → Prop} {c : Code}

theorem join {α : Type} {l : List α} {f : α → Code}
    (h : ∀ x∈l, Checked P M H D B (f x)) : Checked P M H D B (l.flatMap f) := by
  induction l with
  | nil => exact .empty
  | cons x xs ih => exact .cat (h _ (.head _)) (ih fun y m => h _ (.tail x m))

def Legal (P : Log → Prop) (M H D : Nat) : TraceFinal.Instr → Prop
  | .note o => (∃ es, P es ∧ o∈es) ∨ OfferStep M H D (.note o)
  | .store x => Index (initId M x.1) (6*M*M) ∧ x.2<infCost

theorem legal (hc : Checked P M H D B c) : RushRearSafe.Covers (Legal P M H D) c := by
  induction hc with
  | empty => exact nil
  | cat _ _ x y => exact RushRearSafe.cat.mpr ⟨x,y⟩
  | @block es h =>
    intro i m
    obtain ⟨o,mo,rfl⟩ := List.mem_map.mp m
    exact Or.inl ⟨es,h,mo⟩
  | put x h =>
    intro i m
    cases i with
    | note o => exact Or.inr (h _ m)
    | store z =>
      have t := h _ m
      cases t with | store ix v => exact ⟨ix,v⟩

def startInit (_ : Nat) := infCost
def stateAt (M : Nat) (c : Code) := (issue M c startInit).2

def Writes (M : Nat) (c : Code) :=
  ∀ (p q : Code) (x : Item), c=p++.store x::q →
    let a := stateAt M p
    let i := initId M x.1
    let z := min (a i) x.2
    Index i (6*M*M) ∧ (∀ w : Nat, 32≤w → i % 2^w=i) ∧
    a i≤infCost ∧ x.2<infCost ∧ Machine (a i) ∧ Machine x.2 ∧ Machine z ∧
    (issue M c startInit).1=(issue M p startInit).1++
      [.read "init" i (a i),.write "init" i z]++(issue M q (putEntry M a x)).1 ∧
    stateAt M c=(issue M q (putEntry M a x)).2 ∧
    stateAt M (p++[.store x]) i=z ∧
    (∀ k, k≠i → stateAt M (p++[.store x]) k=a k) ∧
    (∀ n, a i≤n ↔ infCost≤n ∨ ∃ t v, (t,v)∈commits p ∧ initId M t=i ∧ v≤n)

theorem writes (hc : Checked P M H D B c) : Writes M c := by
  intro p q x cut a i z
  have ok := legal hc (.store x) (by rw [cut]; simp)
  obtain ⟨ix,hx⟩ : Index i (6*M*M) ∧ x.2<infCost := ok
  have old (n : Nat) : a i≤n ↔ infCost≤n ∨ ∃ t v, (t,v)∈commits p ∧ initId M t=i ∧ v≤n := by
    unfold a stateAt
    rw [issue_val]
    exact fill_le ..
  have le := (old infCost).mpr (.inl (Nat.le_refl _))
  refine ⟨ix,fun w hw => (unsigned_index ix hw).2.2.2.1,le,hx,?_,?_,?_,?_,?_,?_,?_,old⟩
  · unfold Machine; unfold infCost at le; omega
  · unfold Machine; unfold infCost at hx; omega
  · unfold Machine z; unfold infCost at hx; omega
  · rw [cut,issue_split,issue]; simp only [pre,List.append_assoc]; rfl
  · rw [cut]; unfold stateAt; rw [issue_split,issue]; rfl
  · unfold stateAt; rw [issue_split]; change putEntry M a x i=z
    exact if_pos rfl
  · intro k ne
    unfold stateAt; rw [issue_split]; change putEntry M a x k=a k
    exact if_neg (Ne.symm ne)

-- One derivation consumes both tapes in order. A store contributes precisely two Ops.
inductive Replay (P : Log → Prop) (M H D : Nat) :
    (Nat → Nat) → Code → Log → (Nat → Nat) → Prop where
  | done (a) : Replay P M H D a [] [] a
  | note {o a c es b} : Legal P M H D (.note o) → Replay P M H D a c es b →
      Replay P M H D a (.note o::c) (o::es) b
  | store {x : Item} {a : Nat → Nat} {c es b} :
      Index (initId M x.1) (6*M*M) → a (initId M x.1)≤infCost → x.2<infCost →
      Replay P M H D (putEntry M a x) c es b →
      Replay P M H D a (.store x::c)
        (.read "init" (initId M x.1) (a (initId M x.1))::.write "init" (initId M x.1)
          (min (a (initId M x.1)) x.2)::es) b

theorem replay (hc : Checked P M H D B c) :
    Replay P M H D startInit c (issue M c startInit).1 (stateAt M c) := by
  have go (xs : Code) (h : RushRearSafe.Covers (Legal P M H D) xs) (a : Nat → Nat) (ha : ∀ i, a i≤infCost) :
      Replay P M H D a xs (issue M xs a).1 (issue M xs a).2 := by
    induction xs generalizing a with
    | nil => exact .done a
    | cons e xs ih =>
      obtain ⟨he,ht⟩ := cons.mp h
      cases e with
      | note o => exact .note he (ih ht _ ha)
      | store x =>
        exact .store he.1 (ha _) he.2 (ih ht _ (by
          intro i; unfold putEntry; split
          · exact Nat.le_trans (Nat.min_le_left ..) (ha i)
          · exact ha i))
  exact go c (legal hc) _ fun _ => Nat.le_refl _
#print axioms join
#print axioms legal
#print axioms writes
#print axioms replay
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
