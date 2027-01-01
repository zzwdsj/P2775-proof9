import TerminalCalls
namespace P2775Temporal
namespace Scan
abbrev Policy := List Layer → List Layer → Calls → Nat → Nat

def reduceCalls (L : Calls) (rs : List Layer) (C : Nat) :=
  L.filter fun (t,c) => decide (c+lower rs t-cut t≤C)

theorem reduce_spec (L : Calls) (rs : List Layer) (C : Nat) :
    pricesOf (reduceCalls L rs C)=tighten C rs (pricesOf L) := by
  funext t c
  simp [pricesOf,reduceCalls,tighten]
#print axioms reduce_spec

def LoopPlan.run (policy : Policy) {rs : List Layer} (q : LoopPlan rs)
    (L : Calls) (B : Nat) : Nat × List Nat :=
  match q with
  | .last (r:=r) _ => (B,endCalls L B r)
  | .station (r:=r) (rs:=tail) _ _ p =>
      p.run policy (switchRow (stationCalls L B r tail)) B
  | .chain (cs:=cs) (rs:=tail) _ _ _ p =>
      let cur := switchRow (chainCalls L B cs tail)
      let C := policy cs tail cur B
      if C<B then p.run policy (reduceCalls cur tail C) C else p.run policy cur B

theorem run_forward {n : Nat} (hi : n<1000) (policy : Policy)
    {rs : List Layer} (q : LoopPlan rs) (env : SafeList n rs)
    (L : Calls) (B : Nat) (safe : SafeTable n rs (pricesOf L)) :
    Forward (pricesOf L) rs B (q.run policy L B).1 (answers (q.run policy L B).2) := by
  induction q generalizing L B with
  | last h =>
    simp only [LoopPlan.run,answers_spec]
    exact .last h
  | @station r tail g bit p ih =>
    let M := stationCalls L B r tail
    have en : Enumerates (stationStream (pricesOf L) B r tail) (grouped M) := by
      rw [← station_calls]; exact grouped_enum _
    obtain ⟨bd,next⟩ := safe_pack (safe_station safe env g.1 bit) hi en
    have e := switch_spec bd
    rw [← e] at next
    have recu := ih (fun _ m => env _ (.tail _ m)) _ B next
    rw [e] at recu
    exact .station g bit en bd recu
  | @chain cs tail ne plain edge p ih =>
    let M := chainCalls L B cs tail
    have en : Enumerates (corridorStream (pricesOf L) B cs tail) (grouped M) := by
      rw [← chain_calls]; exact grouped_enum _
    obtain ⟨bd,next⟩ := safe_pack (safe_chain safe env plain ne) hi en
    have ev : SafeList n tail := fun _ m => env _ (List.mem_append_right _ m)
    have e := switch_spec bd
    rw [← e] at next
    apply Forward.corridor ne plain edge en bd
    rw [← e]
    simp only [LoopPlan.run]
    split
    · rename_i lt
      apply Forward.shrink lt
      rw [← reduce_spec]
      apply ih ev
      rw [reduce_spec]
      exact fun _ _ m => next _ _ m.1
    · exact ih ev _ _ next
#print axioms run_forward
end Scan
end P2775Temporal
