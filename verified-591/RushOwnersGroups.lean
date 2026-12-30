import RushOwnersVerified
namespace P2775Temporal.Scan.FinalIntegration.RushOwners
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- No extra gatherAt can be introduced by a raw instruction or a payment.
theorem middle_none (j : Job T W) (a : ForwardTables) (M B : Nat) (e : Event)
    (name : String) (v : Nat) (sk : Option Nat) :
    Piece.gatherAt name v sk ∉ middle j a M B e := by
  intro h
  obtain ⟨s,_,m⟩ := List.mem_flatMap.mp h
  cases s <;> simp [decorate] at m
#print axioms middle_none

theorem group_complete (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (M B : Nat) (p l : List Event) (cut : traceKeys j a=p++l)
    (name : String) (v : Nat) (sk : Option Nat)
    (m : Piece.gatherAt name v sk ∈ flow j a M B p l) :
    let t := rootTrace j.adj W.holes name v sk
    code j (.gatherAt name v sk)=notes (t.flatMap (markOp W.holes)) ∧
    GroupLife T.vertices.length W.holes t := by
  suffices h : T.valid v ∧ v≠T.root by
    obtain ⟨a,b⟩ := root_life j name v sk h.1 h.2
    exact ⟨congrArg notes a.symm,b⟩
  induction l generalizing p with
  | nil => simp [flow] at m
  | cons e l ih =>
    rw [flow] at m
    rcases List.mem_append.mp m with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · cases e with
          | note => simp [before] at h
          | emplace z b =>
            have sub := (emplace_space j u p l z b cut (fun _ => []) (fun _ _ => Nat.zero_le _)).1
            obtain ⟨c,d,k⟩ := seed_site j.adj j.vs j.ns (sub.subset (show z∈held p z by simp [held]))
            obtain ⟨y,t,_⟩ := (j.adj.kid c d).mp k
            cases b <;> simp [before] at h
            · obtain ⟨_,rfl,_⟩ := h
              exact ⟨y,t⟩
            · rcases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
              · exact ⟨y,t⟩
              · exact ⟨c,d⟩
        · exact False.elim (middle_none j a M B e name v sk h)
      · cases e with
        | note => simp [after] at h
        | emplace z b =>
          cases g : (scopeSeeds (invocation z) l).isEmpty <;> simp [after,g] at h
    · exact ih (p++[e]) (by simpa only [List.append_assoc,List.singleton_append] using cut) h
#print axioms group_complete

theorem rear_frames (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) (name : String) (v : Nat) (sk : Option Nat)
    (m : Piece.gatherAt name v sk ∈ rear j a B) :
    let t := rootTrace j.adj W.holes name v sk
    code j (.gatherAt name v sk)=notes (t.flatMap (markOp W.holes)) ∧
    GroupLife T.vertices.length W.holes t :=
  group_complete j u (entryWidth j a) B [] (traceKeys j a) rfl name v sk m
#print axioms rear_frames

end P2775Temporal.Scan.FinalIntegration.RushOwners
