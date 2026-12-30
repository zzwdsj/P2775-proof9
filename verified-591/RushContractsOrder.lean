import FinalIntegrationNodeScope
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
variable {T : RootedTree} {W : World} {a : ForwardTables}

-- Mathematical vector<int> ordering for representable nonnegative depths.
def rushVecLT : List Nat → List Nat → Prop
  | [], [] => False
  | [], _::_ => True
  | _::_, [] => False
  | x::xs, y::ys => x < y ∨ (x = y ∧ rushVecLT xs ys)

theorem rushVecOrder (l r : List Nat) :
    ((lexRead l r).1 = .lt ↔ rushVecLT l r) ∧
    ((lexRead l r).1 = .gt ↔ rushVecLT r l) ∧
    (lexRead l r).2 = (lexRead r l).2 := by
  induction l generalizing r with
  | nil => cases r <;> simp [lexRead,rushVecLT]
  | cons x xs ih =>
    cases r with
    | nil => simp [lexRead,rushVecLT]
    | cons y ys =>
      rcases Nat.lt_trichotomy x y with h|h|h
      · simp [lexRead,rushVecLT,h,Nat.ne_of_lt h,Ne.symm (Nat.ne_of_lt h),Nat.not_lt.mpr (Nat.le_of_lt h)]
      · subst y
        simpa [lexRead,rushVecLT] using ih ys
      · simp [lexRead,rushVecLT,h,Nat.ne_of_lt h,Ne.symm (Nat.ne_of_lt h),Nat.not_lt.mpr (Nat.le_of_lt h)]
#print axioms rushVecOrder

def rushLess (x y : Vectors) : Prop :=
  x.bit.toNat < y.bit.toNat ∨ (x.bit = y.bit ∧
    (rushVecLT x.yo y.yo ∨ (x.yo = y.yo ∧ rushVecLT x.yf y.yf)))

theorem rushTupleOrder (x y : Vectors) :
    ((tupleRead x y).1 = .lt ↔ rushLess x y) ∧
    ((tupleRead x y).1 = .gt ↔ rushLess y x) ∧
    (tupleRead x y).2 = (tupleRead y x).2 := by
  have a := rushVecOrder x.yo y.yo
  have b := rushVecOrder x.yf y.yf
  by_cases e : x.bit=y.bit
  · by_cases h : x.yo=y.yo
    · have k : ¬rushVecLT x.yo y.yo ∧ ¬rushVecLT y.yo x.yo := by
        rw [← a.1,← a.2.1,(lex_read ..).1.mpr h]
        decide
      simp [tupleRead,rushLess,e,h,(lex_read ..).1,show ¬rushVecLT y.yo y.yo by simpa [h] using k.1,
        b.1,b.2.1,b.2.2]
    · simp [tupleRead,rushLess,e,h,Ne.symm h,(lex_read ..).1,a.1,a.2.1,a.2.2]
  · cases p : x.bit <;> cases q : y.bit <;> simp [p,q] at e <;> simp [tupleRead,rushLess,p,q]
#print axioms rushTupleOrder

theorem rushEquivalent (x y : Vectors) :
    (¬rushLess x y ∧ ¬rushLess y x) ↔ triple x=triple y := by
  rw [← (rushTupleOrder x y).1,← (rushTupleOrder x y).2.1]
  change _ ↔ (x.bit,x.yo,x.yf)=(y.bit,y.yo,y.yf)
  rw [← (tuple_read ..).1]
  cases (tupleRead x y).1 <;> simp
#print axioms rushEquivalent

theorem rushEmplace (j : Job T W) {p q : List Event} {z : Seed} {b : Bool}
    (cut : traceKeys j a=p++.emplace z b::q)
    (stored : List Seed) (rep : ∀ y, y ∈ stored ↔ y ∈ liveNodes p z) :
    b=true ↔ ∀ y∈stored, rushLess (seedVectors j z) (seedVectors j y) ∨
      rushLess (seedVectors j y) (seedVectors j z) := by
  rw [insertion_result j cut]
  simp only [rep]
  constructor
  · intro f y m
    by_cases h : rushLess (seedVectors j z) (seedVectors j y)
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun g => f y m ((rushEquivalent ..).mp ⟨h,g⟩).symm)
  · intro f y m e
    have k := (rushEquivalent (seedVectors j z) (seedVectors j y)).mpr e.symm
    exact (f y m).elim k.1 k.2
#print axioms rushEmplace

end P2775Temporal.Scan.FinalIntegration

