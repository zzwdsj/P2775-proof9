import MainFinalRound
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {T : RootedTree} {W : World} {I : InputTree} {a : ForwardTables}

def Job.live (j : Job T W) (a : ForwardTables) (init : Option Label) :=
  if 80≤a.n then j.livePlay a init 9 {} a.n blank.loc []
  else j.livePlay a init 1 {} infCost blank.loc []

theorem Job.live_eq (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (init : Option Label) : j.live a init=some j.numeric := by
  rw [Job.live,Job.numeric,u.size]
  split
  · exact j.live_play u init 9 {} _ (by have := j.hi; unfold infCost; omega)
  · exact j.live_play u init 1 {} _ (Nat.le_refl _)
#print axioms Job.live_eq

-- Outer none is a physical failure, some none is the ordinary no-solution result.
noncomputable def Board.source (b : Board I W) (init : Option Label) : Option (Option Nat) :=
  if f : W.holes W.robot=true then
    match pathFrom I.g I.n I.t W.robot with
    | .hit line =>
      if line.all W.holes then some (some (line.length-1))
      else if ne : W.robot≠I.t then
        ((b.job f ne).live (I.tables line W.holes) init).map Prod.snd
      else none
    | _ => none
  else some none

theorem Board.source_eq (b : Board I W) (init : Option Label) :
    b.source init=some b.numeric := by
  unfold Board.source Board.numeric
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
      rw [dif_pos ne,dif_pos ne,(b.job f ne).live_eq (I.located b.start (I.path_spec b.start) W.holes)]
      rfl
  · rfl
#print axioms Board.source_eq

theorem Board.source_spec (b : Board I W) (init : Option Label) (B : Nat) :
    I.within W B ↔ ∃ c, b.source init=some (some c) ∧ c≤B := by
  rw [b.source_eq]
  simpa only [Option.some.injEq] using b.numeric_spec B
#print axioms Board.source_spec

theorem Board.source_impossible (b : Board I W) (init : Option Label) :
    b.source init=some none ↔ ∀ B, ¬I.within W B := by
  simp only [b.source_spec init,b.source_eq,Option.some.injEq]
  cases b.numeric with
  | none => simp
  | some c =>
    constructor
    · simp
    · intro h; exact False.elim (h c ⟨c,rfl,Nat.le_refl _⟩)
#print axioms Board.source_impossible
end Scan
end P2775Temporal
