import MainCppStation
import TerminalCalls
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {r : Layer}

def cppTerminalOne (r : Layer) (B : Nat) (t : EntryState) (v : Nat) : List Nat :=
  if t.l≠0 ∨ t.a>1 then [] else
  let give := t.need.toNat
  let z : Pick := ⟨give,0,0,t.a,0⟩
  let m := 1-(t.a:Int)-t.b-own r t z
  if 0≤m ∧ m+ds r z≤(r.side.length:Int) then
    let val := v+(cppPrefix r.side)[m.toNat+ds r z]?.getD 0+give*(r.idx-1)
    if val≤B then [val] else []
  else []

theorem cpp_terminal_one (ord : r.side.Pairwise (· ≤ ·)) (B : Nat) (t : EntryState) (v : Nat) :
    cppTerminalOne r B t v=((terminalCosts r t).map (v+·)).filter (· ≤ B) := by
  let m := lastM r t
  let d := ds r (lastPick t 0)
  have e (a : Nat) : ds r (lastPick t a)=d := rfl
  change (if t.l≠0 ∨ t.a>1 then [] else
    if 0≤m ∧ m+d≤(r.side.length:Int) then
      let val := v+(cppPrefix r.side)[m.toNat+d]?.getD 0+t.need.toNat*(r.idx-1)
      if val≤B then [val] else []
    else [])=_
  simp only [terminalCosts,lastFee,e]
  rw [show lastM r t=m from rfl]
  split
  · rw [if_neg (by omega : ¬(t.l=0 ∧ t.a≤1 ∧ 0≤m ∧ m.toNat+d≤r.side.length))]; rfl
  split
  · rename_i test
    have cap : m.toNat+d≤r.side.length := by omega
    rw [if_pos (by omega : t.l=0 ∧ t.a≤1 ∧ 0≤m ∧ m.toNat+d≤r.side.length)]
    simp [cpp_prefix_read ord _ cap,Nat.add_assoc,List.filter_cons]
  · rw [if_neg (by omega)]; rfl
#print axioms cpp_terminal_one

def cppTerminal (r : Layer) (B : Nat) (L : Calls) :=
  L.flatMap fun (t,v) => cppTerminalOne r B t v

theorem cpp_terminal (ord : r.side.Pairwise (· ≤ ·)) (B : Nat) (L : Calls) :
    cppTerminal r B L=endCalls L B r := by
  simp only [cppTerminal,endCalls,cpp_terminal_one ord]
#print axioms cpp_terminal

theorem cpp_answer (ord : r.side.Pairwise (· ≤ ·)) (B : Nat) (L : Calls) :
    L.foldl (fun a x => (cppTerminalOne r B x.1 x.2).foldl min a) infCost=
      bestCost (endCalls L B r) := by
  rw [← cpp_terminal ord,bestCost,cppTerminal]
  suffices ∀ a, L.foldl (fun b x => (cppTerminalOne r B x.1 x.2).foldl min b) a=
      (L.flatMap fun (t,v) => cppTerminalOne r B t v).foldl min a from this _
  induction L with
  | nil => intro; rfl
  | cons x xs ih =>
    intro a
    rw [List.foldl_cons,List.flatMap_cons,List.foldl_append,ih]
#print axioms cpp_answer
end Scan
end P2775Temporal
