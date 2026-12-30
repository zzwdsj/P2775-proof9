import CorridorCppPrefix
import FriendStoreTail
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {n K H B : Nat} {rs : List Layer} {xs : Calls} {init : Option Label}

-- No abstract label lists in the live state. Only keys, where and nine-slot rows.
structure LiveRows where
  keys : List RowKey
  loc : Locations
  buf : Buf

def liveStart (init : Option Label) (loc : Locations) : LiveRows :=
  ⟨[],loc,fun _ => emptyRow init⟩

def pushLive (init : Option Label) (K H : Nat) (a : Option LiveRows)
    (x : EntryState × Nat) : Option LiveRows := do
  let r ← a
  let k := keyOf x.1
  let i := keyId K H k
  let pos := r.loc i
  let j := pos.getD r.keys.length
  let keys := if pos.isNone then r.keys++[k] else r.keys
  let loc := fun h => if h=i then some j else r.loc h
  let w ← Phys.save init K H r.loc r.keys.length r.buf x
  some ⟨keys,loc,w⟩

theorem live_writes {s : Store} {w : Buf} (h : Writes init K H xs s w) :
    xs.foldl (pushLive init K H) (some (liveStart init blank.loc))=
      some (LiveRows.mk s.keys s.loc w) := by
  induction h with
  | start => rfl
  | push prev idx step ih =>
    rw [List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
    simp only [pushLive,Option.bind_eq_bind,Option.some_bind,step]
    rfl
#print axioms live_writes

abbrev CheckCall := EntryState × Nat → Bool
def pushChecked (init : Option Label) (K H : Nat) (g : CheckCall)
    (a : Option LiveRows) (x : EntryState × Nat) :=
  if g x then pushLive init K H a (cppPost x) else a

theorem live_filter (init : Option Label) (K H : Nat) (g : CheckCall) (l : Calls)
    (a : Option LiveRows) :
    l.foldl (pushChecked init K H g) a=
      ((l.filter g).map cppPost).foldl (pushLive init K H) a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases e : g x <;> simp [pushChecked,e,ih]
#print axioms live_filter

-- Clear the address for each row before dumping its active prefix.
def liveAdvance (K H : Nat) (buf : Buf) : Nat → Locations → List RowKey →
    Option (Calls × Locations)
  | _,loc,[] => some ([],loc)
  | i,loc,k::ks => do
    let z := fun h => if h=keyId K H k then none else loc h
    let l ← dump (buf i).v 0 (buf i).sz
    let tail ← liveAdvance K H buf (i+1) z ks
    some (Phys.pack k l ++ tail.1,tail.2)

theorem live_advance (K H : Nat) (w : Buf) (ks : List RowKey) (i : Nat) (loc : Locations) :
    liveAdvance K H w i loc ks=
      (emit w i ks).map (fun l => (l,clearLoc K H loc ks)) := by
  induction ks generalizing i loc with
  | nil => rfl
  | cons k ks ih =>
    rw [liveAdvance,emit,ih]
    cases dump (w i).v 0 (w i).sz <;> cases emit w (i+1) ks <;> rfl
#print axioms live_advance

def liveSegment (init : Option Label) (K H : Nat) (g : CheckCall) (loc : Locations)
    (raw : Calls) : Option (Calls × Locations) := do
  let a ← raw.foldl (pushChecked init K H g) (some (liveStart init loc))
  liveAdvance K H a.buf 0 a.loc a.keys

theorem live_segment (init : Option Label)
    (cf : Certified n K H (cppSaved B rs xs)) :
    liveSegment init K H (cppGuard B rs) blank.loc xs=
      some (switchRow (cppSaved B rs xs),blank.loc) := by
  obtain ⟨w,wr,_,out,cl⟩ := cf.2.2.2 init
  unfold liveSegment
  rw [live_filter,← cppSaved,live_writes wr]
  change liveAdvance K H w 0 _ _=_
  rw [live_advance,out,cl]
  rfl
#print axioms live_segment
end Scan
end P2775Temporal
