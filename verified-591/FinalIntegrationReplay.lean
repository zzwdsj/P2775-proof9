import FinalIntegrationCorridor
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i B : Nat} {rs : List Layer} {L : Calls}

def Replay (a : ForwardTables) (n K H : Nat) (v : Part) :=
  match v with
  | .st i B r tail L =>
    let b := produced K H (cppSaved B tail (cppStation r tail L))
    ∀ c : Phys.Caps, replayCapacity (station a zeroed K H i B r blank.loc L).1 (fresh c L.length)=
      TraceFinal.Caps.mk (buffers c b).2 {(buffers c b).1 with size := 0}
  | .co i B p cs tail L =>
    let b := produced K H (cppSaved B tail (cppCorridor i n B cs tail L))
    ∀ c : Phys.Caps, replayCapacity (chain a zeroed K H i n B cs blank.loc L).1 (fresh c L.length)=
      TraceFinal.Caps.mk (buffers c b).2 {(buffers c b).1 with size := 0}
  | .last r B L => ∀ c, replayCapacity (expand a zeroed n K H v) (fresh c L.length)=fresh c 0
  | .stop => ∀ c, replayCapacity (expand a zeroed n K H v) c=c

theorem terminal_neutral (r : Layer) (B ans : Nat) (l : Calls) (c : TraceFinal.Caps) :
    replayCapacity (terminal r B ans l).1 c=c := by
  induction l generalizing ans with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨t,v⟩
    rw [terminal]
    simp only [capacity_append]
    have e : replayCapacity (terminalOne r B ans t v).1 c=c := by
      unfold terminalOne
      dsimp only
      all_goals repeat' first | rfl | split
    rw [e,ih]
#print axioms terminal_neutral

theorem replay_parts (q : LoopPlan rs) (f : CppAt n K H i rs L) (u : Located a n i rs)
    (bud : B≤infCost) (p : Trials) : ∀ v∈pieces a n i p q L B, Replay a n K H v := by
  induction q generalizing i L B p with
  | @last r h =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; exact fun _ => rfl
    intro v m
    obtain rfl := List.mem_singleton.mp m
    rw [Replay]
    intro c
    simp only [expand,capacity_append,prefix_neutral,terminal_neutral]
    rfl
  | @station r tail g bit t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; exact fun _ => rfl
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact station_buffer f u g bit bud zeroed
    obtain ⟨eq,next⟩ := f.station g bit bud
    rw [eq] at m
    exact ih next (Located.next (cs:=[r]) (rs:=tail) u) bud p v m
  | @chain cs tail ne pl edge t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; exact fun _ => rfl
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact chain_buffer f u ne pl bud zeroed
    obtain ⟨eq,next,_⟩ := f.chain ne pl bud
    have sc := f.scores ne pl edge bud u
    simp only [outputRows,scores_trim sc,List.nil_append,cpp_trim] at m
    rw [eq] at m
    split at m
    · rename_i lt
      exact ih (next.reduce _) u.next (Nat.le_trans (Nat.le_of_lt lt) bud) _ v m
    · exact ih next u.next bud p v m
#print axioms replay_parts

theorem replay_pass (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {d : StageData} (m : d∈order j a zeroed) :
    ∀ v∈segments j a d, Replay a T.vertices.length (a.count targets 1) (a.count holes 1) v := by
  rw [order,(driver_cut j u zeroed).2] at m
  have bud := stage_bound j m
  unfold segments inputCalls
  rw [entries_val,j.entry_at u bud,j.xor_entries,u.counts,u.counts]
  exact replay_parts _ (j.cpp_at _) u bud _
#print axioms replay_pass

theorem verified_model (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧
      (∀ l w s, Executes b zeroed l w s → l=es ∧ w=v ∧ s=out) ∧
      b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      out=(match b.numeric with
        | none => "No solution!\n"
        | some c => toString (c:Int) ++ "\n") ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) ∧
      (v= -1 ↔ ∀ B, ¬I.within W B) ∧ Safety b ∧ Initial I W ∧ Branch b es v out ∧
      (∀ (f : W.holes W.robot=true) (ne : W.robot≠I.t),
        let t := I.tables (line I W) W.holes
        let j := b.job f ne
        ∀ d∈order j t zeroed, ∀ v∈segments j t d,
          Replay t I.tree.vertices.length (t.count targets 1) (t.count holes 1) v) := by
  obtain ⟨es,v,out,h,e,c,r,p,o,no,s,i,k⟩ := integrated b
  refine ⟨es,v,out,h,e,c,r,p,o,no,s,i,k,?_⟩
  intro f ne t j d m
  exact replay_pass j (I.located b.start (I.path_spec b.start) W.holes) m
#print axioms verified_model
end P2775Temporal.Scan.FinalIntegration
