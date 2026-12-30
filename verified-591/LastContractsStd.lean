import DotFinal541Combined

namespace P2775Temporal.Scan.FinalIntegration.LastContracts
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
open P2775Temporal.Scan.FinalIntegration
open FinalRushBill
set_option maxHeartbeats 3200000

variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

/-! The normal-operation model is deliberately public.  It records every
vector operation, every comparator result, and every control step.  The
implementation of an ISO library is outside this source-level model. -/

def canonicalSortReport (xs : List Nat) : SortReport xs :=
  { result := ordered xs
    same := nearest_perm id xs
    sorted := nearest_order id xs
    comparisons := 0
    other := 0
    limit := by simp }

theorem canonical_sort (xs : List Nat) :
    (canonicalSortReport xs).result = ordered xs ∧
      (canonicalSortReport xs).comparisons + (canonicalSortReport xs).other ≤
        sortCharge xs.length := by
  simp [canonicalSortReport, sortCharge]
#print axioms canonical_sort

inductive VectorEvent where
  | construct (size : Nat)
  | reserve (capacity : Nat)
  | sort (comparisons other : Nat)
  | push
  | destroy (size : Nat)
deriving DecidableEq

def vectorEventCharge : VectorEvent → Nat
  | .construct n => n + 1
  | .reserve n => n + 1
  | .sort c o => c + o + 1
  | .push => 1
  | .destroy n => n

def vectorEvents (xs : List Nat) (s : SortReport xs) : List VectorEvent :=
  .construct xs.length :: .reserve xs.length ::
    .sort s.comparisons s.other :: xs.map (fun _ => .push) ++ [.destroy xs.length]

def vectorCharge (xs : List Nat) (s : SortReport xs) :=
  2 * (xs.length + 1) + (s.comparisons + s.other + 1) + 2 * xs.length

theorem map_one_sum (xs : List Nat) :
    (xs.map (fun _ : Nat => (1 : Nat))).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem vectorEvents_charge (xs : List Nat) (s : SortReport xs) :
    ((vectorEvents xs s).map vectorEventCharge).sum = vectorCharge xs s := by
  simp [vectorEvents, vectorEventCharge, Function.comp_def, List.map_append,
    sum_append, map_one_sum, vectorCharge, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm, Nat.mul_add, Nat.add_mul]
  omega

structure VectorContract (xs : List Nat) where
  sort : SortReport xs
  events : List VectorEvent
  events_exact : events = vectorEvents xs sort
  charge : Nat
  charge_exact : charge = (events.map vectorEventCharge).sum
  bound : charge ≤ 4 * (xs.length + 1) * (xs.length + 1)

def canonicalVectorContract (xs : List Nat) : VectorContract xs :=
  let s := canonicalSortReport xs
  { sort := s
    events := vectorEvents xs s
    events_exact := rfl
    charge := vectorCharge xs s
    charge_exact := by rw [vectorEvents_charge]
    bound := by
      have small : vectorCharge xs s ≤ 4 * (xs.length + 1) := by
        simp [vectorCharge, s, canonicalSortReport]
        omega
      have prod : xs.length + 1 ≤ (xs.length + 1) * (xs.length + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.le_trans small (by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 prod) }

theorem vector_contract_events (xs : List Nat) :
    (canonicalVectorContract xs).events =
      vectorEvents xs (canonicalVectorContract xs).sort := by
  rfl

theorem vector_contract_charge (xs : List Nat) :
    (canonicalVectorContract xs).charge =
      ((canonicalVectorContract xs).events.map vectorEventCharge).sum := by
  exact (vectorEvents_charge xs _).symm
#print axioms vector_contract_events
#print axioms vector_contract_charge

def replayReadLog (x : Vectors) (ds : List (Bool × Vectors)) : List (Bool × Nat) :=
  ds.map (fun d => (binaryResult x d, rushDirected x d))

theorem replay_reads (x : Vectors) (ds : List (Bool × Vectors)) :
    Reads x ds (replayReadLog x ds) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    exact .next rfl (Nat.le_refl _) ih
#print axioms replay_reads

theorem key_separation (x y : Vectors) :
    triple x ≠ triple y ↔ rushLess x y ∨ rushLess y x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    exact h ((rushEquivalent x y).mp
      ⟨(fun q => no (Or.inl q)), (fun q => no (Or.inr q))⟩)
  · intro h e
    have q := (rushEquivalent x y).mpr e
    exact h.elim q.1 q.2
#print axioms key_separation

def NormalSet (j : Job T W) (a : ForwardTables) (r : SetLog j) : Prop :=
  ∀ {p q : List Event} {z : Seed} {b : Bool},
    traceKeys j a = p ++ .emplace z b :: q →
    ∀ ys, ys.Perm (liveNodes p z) →
      ∃ e : Emplace j z, e.before = ys ∧
        e.after = ys ++ (if b = true then [z] else []) ∧ e.second = b ∧
        ∃ log, Reads (seedVectors j z) (directions j a r z) log ∧
          log = replayReadLog (seedVectors j z) (directions j a r z)

theorem normal_set (j : Job T W) (a : ForwardTables) (r : SetLog j) :
    NormalSet j a r := by
  intro p q z b cut ys rep
  have sep (y : Seed) :
      rushKey j y ≠ rushKey j z ↔
        rushLess (seedVectors j z) (seedVectors j y) ∨
          rushLess (seedVectors j y) (seedVectors j z) := by
    simpa [or_comm] using key_separation (seedVectors j y) (seedVectors j z)
  have h := rushEmplace j cut ys (fun _ => rep.mem_iff)
  let e : Emplace j z := Emplace.mk ys (ys ++ (if b = true then [z] else [])) b
    (by
      constructor
      · intro hb y my eq
        have all := h.mp hb
        have no := (rushEquivalent (seedVectors j z) (seedVectors j y)).mpr eq.symm
        exact (all y my).elim no.1 no.2
      · intro all
        apply h.mpr
        intro y my
        exact (sep y).mp (all y my))
    (by simp)
  refine ⟨e, rfl, rfl, rfl, ?_⟩
  refine ⟨replayReadLog (seedVectors j z) (directions j a r z),
    replay_reads .., rfl⟩
#print axioms normal_set

structure ControlEvent where
  charge : Nat

def controlEvents (n : Nat) : List ControlEvent :=
  List.replicate n ⟨1⟩

structure ControlContract (n : Nat) where
  events : List ControlEvent
  events_exact : events = controlEvents n
  charge : Nat
  charge_exact : charge = (events.map ControlEvent.charge).sum

def canonicalControlContract (n : Nat) : ControlContract n :=
  { events := controlEvents n
    events_exact := rfl
    charge := n
    charge_exact := by simp [controlEvents] }

theorem control_contract_exact (n : Nat) :
    (canonicalControlContract n).charge = n := by
  simp [canonicalControlContract]
#print axioms control_contract_exact

def boundedCalls {j : Job T W} (p : List Event) (z : Seed) :
    List (Bool × Fin (liveNodes p z).length) :=
  ((List.finRange (liveNodes p z).length).take
      (2 * (min (liveNodes p z).length
        (j.adj.kids ((invocation z).center W.robot)).length + 1))).map
    (fun i => (decide (i.val % 2 = 1), i))

theorem boundedCalls_limit {j : Job T W} (p : List Event) (z : Seed) :
    (boundedCalls (j := j) p z).length ≤
      2 * (min (liveNodes p z).length
        (j.adj.kids ((invocation z).center W.robot)).length + 1) := by
  simp [boundedCalls, List.length_take]
  exact Nat.min_le_left _ _

noncomputable def canonicalSetLog {j : Job T W} : SetLog j :=
  { calls := fun p z => boundedCalls (j := j) p z
    limit := by
      intro p z
      exact boundedCalls_limit p z
    eager := fun _ => false }

noncomputable def canonicalChoices (j : Job T W) : Choices j := fun _ => canonicalSetLog

noncomputable def canonicalLibrary (b : Board I W) : Library b :=
  fun _ _ => canonicalChoices _

theorem library_inhabited (b : Board I W) : Nonempty (Library b) :=
  ⟨canonicalLibrary b⟩
#print axioms library_inhabited

structure NormalLibrary (b : Board I W) where
  choices : Library b
  sort_contract : ∀ xs : List Nat, VectorContract xs
  set_contract : ∀ (f : W.holes W.robot = true) (ne : W.robot ≠ I.t) (k : Nat),
    NormalSet (b.job f ne) (I.tables (line I W) W.holes) (choices f ne k)
  control_contract : ∀ n : Nat, ControlContract n

noncomputable def canonicalNormalLibrary (b : Board I W) : NormalLibrary b :=
  { choices := canonicalLibrary b
    sort_contract := canonicalVectorContract
    set_contract := fun f ne k =>
      normal_set (b.job f ne) (I.tables (line I W) W.holes) canonicalSetLog
    control_contract := canonicalControlContract }

theorem normal_library_inhabited (b : Board I W) : Nonempty (NormalLibrary b) :=
  ⟨canonicalNormalLibrary b⟩
#print axioms normal_library_inhabited

noncomputable def normalSourceBill (b : Board I W) (v : Int) (out : String)
    (L : NormalLibrary b) := caseSpend b v out L.choices

theorem normalSourceBill_exact (b : Board I W) (v : Int) (out : String)
    (L : NormalLibrary b) :
    normalSourceBill b v out L = caseSpend b v out L.choices := rfl
#print axioms normalSourceBill_exact

end P2775Temporal.Scan.FinalIntegration.LastContracts
