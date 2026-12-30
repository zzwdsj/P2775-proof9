import MainFinalOutput
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {i n j K H B : Nat} {rs : List Layer} {a : ForwardTables}

-- Partial machine step with exactly one where lookup. A hit neither
-- appends a key nor writes where. The row operation may itself reject.
def directPush (init : Option Label) (K H : Nat) (s : LiveRows) (x : EntryState × Nat) :
    Option LiveRows :=
  let k := keyOf x.1
  let id := keyId K H k
  let label := (x.1.a,x.2)
  match s.loc id with
  | some j => do
    let r ← Phys.add (s.buf j) k.1 label
    some ⟨s.keys,s.loc,fun t => if t=j then r else s.buf t⟩
  | none => do
    let j := s.keys.length
    let r ← Phys.add (emptyRow init) k.1 label
    some ⟨s.keys++[k],fun t => if t=id then some j else s.loc t,
      fun t => if t=j then r else s.buf t⟩

theorem push_direct (init : Option Label) (K H : Nat) (s : LiveRows) (x : EntryState × Nat) :
    pushLive init K H (some s) x=directPush init K H s x := by
  cases e : s.loc (keyId K H (keyOf x.1)) with
  | none =>
    simp only [pushLive,directPush,Phys.save,e,Option.bind_eq_bind,Option.some_bind,
      Option.getD_none,Option.isNone_none,if_true]
    cases Phys.add (emptyRow init) (keyOf x.1).1 (x.1.a,x.2) <;> rfl
  | some j =>
    have loc : (fun t => if t=keyId K H (keyOf x.1) then some j else s.loc t)=s.loc := by
      funext t
      split
      · subst t; exact e.symm
      · rfl
    simp only [pushLive,directPush,Phys.save,e,Option.bind_eq_bind,Option.some_bind,
      Option.getD_some,Option.isNone_some,Bool.false_eq_true,if_false,loc]
    cases Phys.add (s.buf j) (keyOf x.1).1 (x.1.a,x.2) <;> rfl
#print axioms push_direct

inductive LBCell where
  | task (row col : Nat)
  | hole (row col : Nat)

-- List of operands of lower. No evaluation order between the two operands of + is assumed.
def operands (j : Nat) (t : EntryState) :=
  if 0≤t.b then [LBCell.task j (t.a+t.l+t.b.toNat)]
  else [LBCell.task j (t.a+t.l),LBCell.hole j (-t.b).toNat]

def LBCell.valid (a : ForwardTables) : LBCell → Prop
  | .task row col | .hole row col => row≤a.D ∧ col≤a.n

def LBCell.get (a : ForwardTables) : LBCell → Nat
  | .task row col => fillLB a.n a.D (roomAt a.D a.layer targets false) row col
  | .hole row col => fillLB a.n a.D (roomAt a.D a.layer holes true) row col

def gateCells (B j : Nat) (t : EntryState) := if B<infCost then operands j t else []

theorem Located.operands_ok (u : Located a n (j+1) rs) {t : EntryState}
    (col : CppColumns n t) :
    (∀ c∈operands j t, LBCell.valid a c) ∧
    ((operands j t).map (LBCell.get a)).sum=lower rs t := by
  obtain ⟨bound,e⟩ := u.at_row t col
  rw [← e]
  have size := u.size
  unfold CppColumns right left at col
  unfold operands ForwardTables.read tableLower
  dsimp only
  split <;> simp [LBCell.valid,LBCell.get] <;> omega
#print axioms Located.operands_ok

theorem Located.save_step (u : Located a n (j+1) rs) (init : Option Label) (K H B : Nat)
    (s : LiveRows) (x : EntryState × Nat) (col : CppColumns n x.1) :
    (∀ c∈gateCells B j x.1, LBCell.valid a c) ∧
    pushChecked init K H (atGuard a j B) (some s) x=
      if B<infCost ∧ x.2+((gateCells B j x.1).map (LBCell.get a)).sum>B then some s
      else directPush init K H s (cppPost x) := by
  obtain ⟨valid,e⟩ := u.operands_ok col
  rw [pushChecked,u.guard B x col,push_direct]
  by_cases finite : B<infCost
  · simp only [gateCells,finite,if_true,e,cppGuard,decide_eq_true_eq,true_and]
    exact ⟨valid,by split <;> split <;> first | rfl | omega⟩
  · simp [gateCells,cppGuard,finite]
#print axioms Located.save_step

theorem live_empty (init : Option Label) (K H : Nat) (g : CheckCall) (loc : Locations) :
    liveSegment init K H g loc []=some ([],loc) := rfl
#print axioms live_empty
end Scan
end P2775Temporal
