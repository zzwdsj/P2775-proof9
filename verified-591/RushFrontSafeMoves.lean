import RushFrontSafeSlots
namespace P2775Temporal.Scan.FinalIntegration.RushFrontSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {n K H i j B C : Nat} {rs cs : List Layer} {raw L : Calls}

-- Source and staging arrays contain only live elements. Life checks the
-- indices independently on the identical Micro stream.
variable {α : Type}
def valueStep (copy : α → α) (x : α) (s : List α × List α) :
    Micro → List α × List α
  | .allocate _ => (s.1,[])
  | .copy i => (s.1,s.2++(s.1[i]?.map copy).toList)
  | .destroy i => (s.1.take i,s.2)
  | .replace => (s.2,[])
  | .construct _ => (s.1++[x],s.2)
  | .release => ([],[])

theorem clone_values (copy : α → α) (x : α) (l : List α) (i : Nat) (le : i≤l.length) :
    (clones i).foldl (valueStep copy x) (l,[])=(l,(l.take i).map copy) := by
  induction i with
  | zero => simp [clones]
  | succ i ih =>
    rw [clones,List.range_succ,List.map_append,List.foldl_append,← clones,ih (by omega)]
    have lt : i<l.length := by omega
    rw [List.take_succ_eq_append_getElem lt,List.map_append]
    simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,valueStep,List.getElem?_eq_getElem lt]
    <;> rfl
#print axioms clone_values

theorem retire_values (copy : α → α) (x : α) (l t : List α) (i : Nat) (le : i≤l.length) :
    (retire l.length i).foldl (valueStep copy x) (l,t)=(l.take i,t) := by
  generalize eq : l.length-i=m
  induction m generalizing l with
  | zero =>
    have e : i=l.length := by omega
    simp [retire,e]
  | succ m ih =>
    have e : l.length=i+m+1 := by omega
    rw [retire,eq,List.range'_concat,List.reverse_append,List.map_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,List.map_nil,
      List.cons_append,List.foldl_cons,valueStep]
    have len : (l.take (i+m)).length=i+m := by simp; omega
    have h := ih (l.take (i+m)) (by omega) (by omega)
    simpa [retire,len,show i+m-i=m by omega,List.take_take,Nat.min_eq_left (show i≤i+m by omega)] using h
#print axioms retire_values

theorem relocate_values (copy : α → α) (x : α) (l : List α) (d : Nat) :
    (relocate l.length d).foldl (valueStep copy x) (l,[])=(l.map copy,[]) := by
  rw [relocate,List.foldl_cons,valueStep,List.foldl_append,List.foldl_append,
      clone_values _ _ _ _ (Nat.le_refl _),List.take_length,retire_values _ _ _ _ _ (Nat.zero_le _)]
  rfl
#print axioms relocate_values

def resultVec (l : List α) (x : α) : VecOp → List α
  | .push _ => l++[x]
  | .clear _ => []
  | .resize n => l.take n
  | _ => l

theorem micro_values (copy : α → α) (idc : ∀ y, copy y=y) (x : α) (l : List α)
    (v : Vec) (op : VecOp) (len : l.length=v.size) (valid : proper v op) :
    (micro v op).foldl (valueStep copy x) (l,[])=(resultVec l x op,[]) := by
  have eq : l.map copy=l := by rw [show copy=id from funext idc,List.map_id]
  cases op <;> simp only [proper] at valid
  case push i =>
    rw [micro,List.foldl_append]
    split
    · rfl
    · rw [← len,relocate_values,eq]; rfl
  case clear i =>
    rw [micro,valid,← len,retire_values _ _ _ _ _ (Nat.zero_le _),List.take_zero]; rfl
  case resize i =>
    rw [micro,← len,retire_values _ _ _ _ _ (by omega)]; rfl
  case reserveIf i =>
    rw [micro]
    split
    · rw [← len,relocate_values,eq]; rfl
    · rfl
  all_goals contradiction
#print axioms micro_values

abbrev FullRow := RowKey × Row
def copyFull (x : FullRow) : FullRow := (x.1,copyRow x.2)

def ValuesAt (s : TraceFinal.Caps) (e : Change) :=
  match e with
  | .row op => ∀ (l : List FullRow) (x : FullRow), l.length=s.rows.size →
      (effects s e).foldl (valueStep copyFull x) (l,[])=(resultVec l x op,[])
  | .cur op => ∀ (l : Calls) (x : Item), l.length=s.cur.size →
      (effects s e).foldl (valueStep copyItem x) (l,[])=(resultVec l x op,[])

def AllMoves (es : Log) :=
  ∀ x op y e, es=x++op::y → event op=[e] → ValuesAt (replayCapacity x dpStart) e

theorem all_moves {job : Job T W} {es : Log}
    (run : Script 0 (tape es) (batches job) (trims job)) : AllMoves es := by
  intro x op y e eq ev
  subst es
  have p := all_cuts (x:=x) (y:=op::y) run
  simp only [AtCut,tape,strip_cons,ev,List.singleton_append] at p
  have ok := (point_storage p).1.2.2
  cases e with
  | row op =>
    exact fun l x len => micro_values copyFull (by intro y; simp [copyFull,copy_row]) x l _ op len ok
  | cur op =>
    exact fun l x len => micro_values copyItem (fun _ => rfl) x l _ op len ok
#print axioms all_moves

end P2775Temporal.Scan.FinalIntegration.RushFrontSafe
