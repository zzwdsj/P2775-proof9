import MainFinalRetry
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {I : InputTree} {W : World}

def returnCode : Option Nat → Int
  | none => -1
  | some c => c

def printCode (v : Int) : String :=
  if v<0 then "No solution!\n" else toString v ++ "\n"

-- Outer none is reserved for invalid access, exhausted fuel or failed path search.
noncomputable def Board.finalCode (b : Board I W) (init : Option Label) : Option Int :=
  if f : W.holes W.robot=true then
    match pathFrom I.g I.n I.t W.robot with
    | .hit line =>
      if line.all W.holes then some ((line.length-1 : Nat) : Int)
      else if ne : W.robot≠I.t then
        ((b.job f ne).strict (I.tables line W.holes) init).map fun z => returnCode z.2
      else none
    | _ => none
  else some (-1)

theorem Board.final_code (b : Board I W) (init : Option Label) :
    b.finalCode init=some (returnCode b.numeric) := by
  unfold Board.finalCode Board.numeric
  split
  · rename_i f
    rw [I.path_spec b.start]
    dsimp only
    split
    · rfl
    · rename_i blocked
      have ne : W.robot≠I.t := by
        intro e
        rw [e] at f blocked
        simp [I.at_target,f] at blocked
      rw [dif_pos ne,dif_pos ne,
        (b.job f ne).strict_eq (I.located b.start (I.path_spec b.start) W.holes)]
      rfl
  · rfl
#print axioms Board.final_code

theorem Board.final_spec (b : Board I W) (init : Option Label) (B : Nat) :
    I.within W B ↔ ∃ c : Nat, b.finalCode init=some (c:Int) ∧ c≤B := by
  rw [b.numeric_spec B,b.final_code]
  cases b.numeric with
  | none => simp [returnCode]
  | some c =>
    simp [returnCode]
    exact ⟨fun h => ⟨c,rfl,h⟩,by rintro ⟨v,e,h⟩; omega⟩
#print axioms Board.final_spec

theorem Board.final_impossible (b : Board I W) (init : Option Label) :
    b.finalCode init=some (-1) ↔ ∀ B, ¬I.within W B := by
  rw [← b.source_impossible init,b.source_eq,b.final_code]
  cases b.numeric <;> simp [returnCode] <;> omega
#print axioms Board.final_impossible

theorem Board.final_output (b : Board I W) (init : Option Label) :
    (b.finalCode init).map printCode=some (match b.numeric with
      | none => "No solution!\n"
      | some c => toString (c:Int) ++ "\n") := by
  rw [b.final_code]
  cases b.numeric <;> simp [returnCode,printCode] <;> intro h <;> omega
#print axioms Board.final_output

theorem Board.final_at_target (b : Board I W) (init : Option Label) (e : W.robot=I.t) :
    b.finalCode init=some (if W.holes W.robot then 0 else -1) := by
  unfold Board.finalCode
  split
  · rename_i f
    rw [I.path_spec b.start]
    simp [e,I.at_target] at f ⊢
    simp [f]
  · rename_i f
    simp [f]
#print axioms Board.final_at_target
end Scan
end P2775Temporal
