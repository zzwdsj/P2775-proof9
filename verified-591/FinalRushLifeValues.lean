import FinalRushLifeHeap
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

open RushFrontSafe
abbrev PairV (α : Type) := List α × List α
def matchesA {α : Type} (l : PairV α) (v : Arena) :=
  l.1.length=v.used ∧ l.2.length=v.built

theorem value_length {α : Type} (cp : α → α) (x : α) (l : PairV α) {a b : Arena} {m : Micro}
    (ok : matchesA l a) (fit : Fits a (a.cap+a.next)) (e : microStep a m=some b) :
    matchesA (valueStep cp x l m) b := by
  obtain ⟨h,g⟩ := ok
  obtain ⟨_,d,_⟩ := fit
  cases m <;> simp only [microStep] at e <;> split at e <;> simp only [Option.some.injEq,
    reduceCtorEq] at e <;> try contradiction
  all_goals subst b
  case copy.isTrue i _ =>
    have lt : i<l.1.length := by omega
    simp [matchesA,valueStep,List.getElem?_eq_getElem lt,h,g]
    <;> omega
  all_goals simp [matchesA,valueStep,h,g] <;> omega
#print axioms value_length

-- Registers follow the emitted source arguments. An unavailable lookup
-- leaves an explicit fault bit, never a proof that the read succeeded.
structure Data where
  rs : PairV FullRow
  cs : PairV Item
  key : RowKey
  arg : Item
  fault : Bool

def emptyData : Data := ⟨([],[]),([],[]),(0,0,false),(⟨0,0,0,false⟩,0),false⟩

def loadLabel (s : Data) (i j : Nat) : Option Item := do
  let (k,r) ← s.rs.1[i]?
  let x ← r.v j
  if j<r.sz then some (labelState k.1 k.2.1 k.2.2 x,x.2) else none

def observe (s : Data) : Op → Data
  | .arg "save" x => {s with key := keyOf x.1}
  | .arg "cur" x => {s with arg := x}
  | .calc "v[i]" [i,j] =>
    match loadLabel s i.toNat j.toNat with
    | some x => {s with arg := x}
    | none => {s with fault := true}
  | .calc "cur[c++]=cur[i]" [c,i] =>
    match s.cs.1[i.toNat]? with
    | some x => {s with cs := (s.cs.1.set c.toNat x,s.cs.2),
                        fault := s.fault || decide (s.cs.1.length≤c.toNat)}
    | none => {s with fault := true}
  | .add i _ _ _ (some y) =>
    match s.rs.1[i]? with
    | some v => {s with rs := (s.rs.1.set i (v.1,y),s.rs.2)}
    | none => {s with fault := true}
  | .add _ _ _ _ none => {s with fault := true}
  | _ => s

def alter (s : Data) (row : Bool) (m : Micro) : Data :=
  if row then {s with rs := valueStep copyFull (s.key,emptyRow zeroed) s.rs m}
  else {s with cs := valueStep copyItem s.arg s.cs m}

def agree (s : Data) (r c : Arena) := matchesA s.rs r ∧ matchesA s.cs c

theorem observe_agree {s r c} (h : agree s r c) (op : Op) : agree (observe s op) r c := by
  unfold observe
  split <;> try exact h
  all_goals split <;> first | exact h | simpa [agree,matchesA] using h
#print axioms observe_agree

structure DHeap where
  r : Arena
  c : Arena
  data : Data

def total (z : DHeap) := 22*(z.r.cap+z.r.next)+5*(z.c.cap+z.c.next)
def sync (z : DHeap) := agree z.data z.r z.c
def validD (allow : Nat → Prop) (z : DHeap) := sync z ∧ allow (total z)

abbrev Detail := Op ⊕ (Bool × Micro)
inductive DStep : DHeap → Detail → DHeap → Prop where
  | note (r c d op) : DStep ⟨r,c,d⟩ (.inl op) ⟨r,c,observe d op⟩
  | row (r c d m v) : microStep r m=some v →
      DStep ⟨r,c,d⟩ (.inr (true,m)) ⟨v,c,alter d true m⟩
  | cur (r c d m v) : microStep c m=some v →
      DStep ⟨r,c,d⟩ (.inr (false,m)) ⟨r,v,alter d false m⟩

def pairAt (row : Bool) (v w : Arena) (d : Data) : DHeap :=
  if row then ⟨v,w,d⟩ else ⟨w,v,d⟩

theorem lift_buffers (allow : Nat → Prop) (row : Bool) (w : Arena) {k a l b}
    (r : Life k a l b) (d : Data) (h : sync (pairAt row a w d))
    (ok : ∀ p q m, l=p++q → play a p=some m → allow (total (pairAt row m w d))) :
    let t := l.foldl (fun s m => alter s row m) d
    Run DStep (validD allow) (pairAt row a w d) (hidden row l) (pairAt row b w t) ∧
      sync (pairAt row b w t) := by
  induction r generalizing d with
  | nil => exact ⟨.nil ⟨h,ok [] [] _ rfl rfl⟩,h⟩
  | @step a e b l u f eq _ ih =>
    have g : Fits a (a.cap+a.next) := ⟨f.1,f.2.1,Nat.le_refl _⟩
    have z : sync (pairAt row b w (alter d row e)) := by
      cases row
      · exact ⟨h.1,value_length copyItem _ _ h.2 g eq⟩
      · exact ⟨value_length copyFull _ _ h.1 g eq,h.2⟩
    obtain ⟨run,res⟩ := ih _ z (by
      intro p q m cut ex
      have sm := ok (e::p) q m (by rw [cut]; rfl) (by rw [play,eq]; exact ex)
      cases row <;> exact sm)
    refine ⟨.cons ⟨h,ok [] _ _ rfl rfl⟩ ?_ run,res⟩
    cases row
    · exact .cur _ _ _ _ _ eq
    · exact .row _ _ _ _ _ eq
#print axioms lift_buffers

theorem fold_data (l : List Micro) (d : Data) :
    l.foldl (fun s m => alter s true m) d =
      {d with rs := l.foldl (valueStep copyFull (d.key,emptyRow zeroed)) d.rs} ∧
    l.foldl (fun s m => alter s false m) d =
      {d with cs := l.foldl (valueStep copyItem d.arg) d.cs} := by
  induction l generalizing d with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih => exact ⟨(ih (alter d true m)).1,(ih (alter d false m)).2⟩
#print axioms fold_data

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
