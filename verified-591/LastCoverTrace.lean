import DotFinal541Combined
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Each row is a source instruction with ordered operands, or a model instruction.
-- Source-only steps are observable even when their projection is empty.
inductive Kind where
  | guard (passed : Bool)
  | arithmetic | fetch | store | step | call | enter | leave | jump
  deriving DecidableEq

structure Obs where
  line : Fin 429
  kind : Kind
  args : List Int

abbrev Film (α : Type) := List (Obs ⊕ α)
abbrev Scene := Film TraceFinal.Instr
abbrev Reel := Film Op

def see {α} (i : Fin 429) (kind : Kind) (args : List Int) : Film α :=
  [.inl ⟨i,kind,args⟩]
def test {α} (i : Fin 429) (args : List Int) (p : Bool) : Film α :=
  see i (.guard p) args
def keep {α} (l : List α) : Film α := l.map Sum.inr
def view {α} (l : Film α) := l.filterMap Sum.getRight?
def extra {α} (l : Film α) := l.filterMap Sum.getLeft?
def logAt (l : Log) : Scene := keep (notes l)
def storeAt (x : Item) : Scene := [.inr (.store x)]

@[simp] theorem view_cat {α} (x y : Film α) : view (x++y)=view x++view y :=
  List.filterMap_append

@[simp] theorem view_many {α β} (l : List β) (f : β → Film α) :
    view (l.flatMap f)=l.flatMap fun z => view (f z) := by
  induction l <;> simp_all [show view ([] : Film α)=[] from rfl]

@[simp] theorem view_see {α} (i k xs) : view (see (α:=α) i k xs)=[] := rfl
@[simp] theorem view_test {α} (i xs p) : view (test (α:=α) i xs p)=[] := rfl
@[simp] theorem view_keep {α} (l : List α) : view (keep l)=l := by
  induction l <;> simp_all [view,keep,Sum.getRight?]
@[simp] theorem view_log (l) : view (logAt l)=notes l := view_keep _
@[simp] theorem view_store (x) : view (storeAt x)=[.store x] := rfl
@[simp] theorem view_nil {α} : view ([] : Film α)=[] := rfl
@[simp] theorem view_if {α} (p : Prop) [Decidable p] (x y : Film α) :
    view (if p then x else y)=if p then view x else view y := by split <;> rfl

-- Inclusive signed source for-loop. Empty ranges still test the initial index.
def countUp {α} (i : Fin 429) (lo hi : Int) (body : Nat → Film α) : Film α :=
  see i .store [lo] ++
  (List.range' lo.toNat (hi+1-lo).toNat).flatMap (fun (x : Nat) =>
    test i [x,hi] (decide ((x:Int)≤hi)) ++ body x ++ see i .step [x,(x:Int)+1]) ++
  test i [lo+(hi+1-lo).toNat,hi] (decide (lo+(hi+1-lo).toNat≤hi))

@[simp] theorem counted {α} (i lo hi) (body : Nat → Film α) :
    view (countUp i lo hi body) =
      (List.range' lo.toNat (hi+1-lo).toNat).flatMap (fun x => view (body x)) := by
  simp [countUp]

theorem count_spec (lo hi : Int) (nonneg : 0≤lo) :
    (∀ x : Nat, x∈List.range' lo.toNat (hi+1-lo).toNat ↔ lo≤x ∧ (x:Int)≤hi) ∧
    lo+(hi+1-lo).toNat=max lo (hi+1) ∧
    decide (lo+(hi+1-lo).toNat≤hi)=false := by
  refine ⟨fun x => ?_,by omega,by simp; omega⟩
  rw [List.mem_range'_1]; omega

def fromZero {α} (i : Fin 429) (hi : Nat) (body : Nat → Film α) : Film α :=
  see i .store [0] ++ (List.range (hi+1)).flatMap (fun (x : Nat) =>
    test i [x,hi] (decide (x≤hi)) ++ body x ++ see i .step [x,x+1]) ++
    test i [hi+1,hi] (decide (hi+1≤hi))

@[simp] theorem zero_counted {α} (i hi) (body : Nat → Film α) :
    view (fromZero i hi body)=(List.range (hi+1)).flatMap fun x => view (body x) := by
  simp [fromZero]

def each {α β} (i : Fin 429) (l : List β) (body : β → Film α) : Film α :=
  see i .enter [l.length] ++ l.flatMap (fun x =>
    test i [] true ++ body x ++ see i .step []) ++ test i [] false

@[simp] theorem each_view {α β} (i) (l : List β) (body : β → Film α) :
    view (each i l body)=l.flatMap fun x => view (body x) := by simp [each]

-- The first failed body test jumps out without executing ++ or testing the tail.
def untilBreak (i : Fin 429) (tag : String) (hi : Nat)
    (probe : Nat → TraceFinal.Run Bool) (detail body : Nat → Scene) : List Nat → Scene
  | [] => test i [hi+1,hi] false ++ logAt [.test tag false]
  | x::xs =>
    test i [x,hi] (decide (x≤hi)) ++ detail x ++
    logAt (.test tag true::(probe x).1) ++
    if (probe x).2 then body x ++ see i .step [x,x+1] ++
      untilBreak i tag hi probe detail body xs else see i .jump [x]

-- A decoration-only generator is typed separately so it cannot emit model code.
def marks {α} (xs : List Obs) : Film α := xs.map Sum.inl
@[simp] theorem marks_view {α} (xs : List Obs) : view (marks (α:=α) xs)=[] := by
  induction xs <;> simp_all [marks,view,Sum.getRight?]

theorem break_view (i tag hi) (probe : Nat → TraceFinal.Run Bool)
    (detail : Nat → List Obs) (body : Nat → Scene) (xs : List Nat) :
    view (untilBreak i tag hi probe (fun x => marks (detail x)) body xs)=
      loop tag probe (fun x => view (body x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [untilBreak,loop]
    simp only [view_cat,view_test,marks_view,view_log,view_if,view_see,ih,
      List.nil_append,List.append_nil]

#print axioms view_cat
#print axioms view_many
#print axioms view_see
#print axioms view_test
#print axioms view_keep
#print axioms view_log
#print axioms view_store
#print axioms view_nil
#print axioms view_if
#print axioms counted
#print axioms count_spec
#print axioms zero_counted
#print axioms each_view
#print axioms marks_view
#print axioms break_view
end P2775Temporal.Scan.FinalIntegration.LastCover
