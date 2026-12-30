import FinalIntegrationFrontTape
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Index by the live cur length on entry. Every complete script ends empty.
inductive Script : Nat → List Change → List Phys.Batch → List Nat → Prop where
  | nil : Script 0 [] [] []
  | clear (old : Nat) : Script old [.cur (.clear old)] [] []
  | beginPass {es bs ts n} : Script n es bs ts →
      Script 0 (pushes .cur 0 n ++ es) ((0,n)::bs) (0::ts)
  | emit {es bs ts} (old : Nat) (b : Phys.Batch) : Script b.2 es bs ts →
      Script old (flushing old b ++ es) (b::bs) (0::ts)
  | shrink {es bs ts} (old : Nat) (b : Phys.Batch) (k : Nat) : k≤b.2 → Script k es bs ts →
      Script old (flushing old b ++ [.cur (.resize k)] ++ es) (b::bs) ((b.2-k)::ts)
  | link {old e f bs cs us vs} : Script old e bs us → Script 0 f cs vs →
      Script old (e++f) (bs++cs) (us++vs)

variable {n K H i B : Nat} {rs : List Layer} {L : Calls}

theorem parts_script (q : LoopPlan rs) (f : CppAt n K H i rs L) (u : Located a n i rs)
    (bud : B≤infCost) (p : Trials) :
    let l := pieces a n i p q L B
    Script L.length (strip event (l.flatMap (expand a zeroed n K H)))
      (l.filterMap (batchOf n K H)) (l.filterMap (trimOf a n)) := by
  induction q generalizing i L B p with
  | @last r h =>
    rw [pieces]
    split
    · rename_i e
      have eq := List.isEmpty_iff.mp e
      subst L; exact .nil
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,expand,
      strip_app,prefix_tape,terminal_tape,List.append_nil]
    exact .clear _
  | @station r tail g bit t ih =>
    rw [pieces]
    split
    · rename_i e
      have eq := List.isEmpty_iff.mp e
      subst L; exact .nil
    obtain ⟨eq,next⟩ := f.station g bit bud
    rw [← eq] at next
    simp only [List.flatMap_cons,List.filterMap_cons,batchOf,trimOf,expand,strip_app,
      station_events f u g bit bud zeroed]
    simp only [strip_cons,strip_nil,event,String.reduceEq,if_false,List.nil_append,List.append_nil]
    exact .emit _ _ (ih next (Located.next (cs:=[r]) (rs:=tail) u) bud p)
  | @chain cs tail ne pl edge t ih =>
    rw [pieces]
    split
    · rename_i e
      have eq := List.isEmpty_iff.mp e
      subst L; exact .nil
    obtain ⟨eq,next,_⟩ := f.chain ne pl bud
    rw [← eq] at next
    have sc := f.scores ne pl edge bud u
    simp only [List.flatMap_cons,List.filterMap_cons,batchOf,trimOf,expand,strip_app,
      chain_events f u ne pl bud zeroed,limit_tape,strip_ite,scores_tape,
      outputRows,scores_trim sc,List.nil_append,cpp_trim]
    split
    · rename_i lt
      simp only [strip_cons,strip_nil,event,String.reduceEq,if_false,List.nil_append,List.append_nil]
      apply Script.shrink
      · exact List.length_filter_le ..
      · exact ih (next.reduce _) u.next (Nat.le_trans (Nat.le_of_lt lt) bud) _
    · simp only [Nat.sub_self]
      simp only [strip_cons,strip_nil,event,String.reduceEq,if_false,List.nil_append,List.append_nil]
      exact .emit _ _ (ih next u.next bud p)
#print axioms parts_script

theorem exit_tape (r : Nat × List Nat) (n : Nat) :
    strip event (if bestCost r.2<infCost ∨ r.1=infCost then exits r
      else exits r++retryOps n r.1)=[] := by
  unfold exits retryOps
  sweep_tape
#print axioms exit_tape

theorem pass_script (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {d : StageData} (m : d∈roundsUsed j) :
    Script 0 (tape (bodyLog j a zeroed d)) (sizes j a d) (retired j a d) := by
  have bud := stage_bound j m
  have f : CppAt T.vertices.length (a.count targets 1) (a.count holes 1)
      1 (rows T W.robot W.holes) (inputCalls j a d) := by
    rw [inputCalls,entries_val,j.entry_at u bud,j.xor_entries,u.counts,u.counts]
    exact j.cpp_at _
  rw [(pass_projection j u zeroed m).1,tape,strip_app,exit_tape,List.append_nil,
    strip_app,show strip event (entries j.adj W.robot W.holes a d.2).1=_
      from entries_tape ..]
  exact .beginPass (parts_script (treePlan j.va j.vs j.ns) f u bud d.1)
#print axioms pass_script

theorem driver_script (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    Script 0 (tape (driver j a zeroed).1) (batches j) (trims j) := by
  have aux (ds : List StageData) (sub : ∀ d∈ds, d∈roundsUsed j) :
      Script 0 (tape (flattenRounds (chunks j a zeroed ds)))
        (ds.flatMap (sizes j a)) (ds.flatMap (retired j a)) := by
    induction ds with
    | nil => exact .nil
    | cons d ds ih =>
      simp only [chunks,List.map_cons,flattenRounds,List.flatMap_cons,tape,strip_app,
        strip_cons,event,List.nil_append]
      exact .link (pass_script j u (sub d (by simp))) (ih fun x h => sub x (by simp [h]))
  have pr := project j u 0
  obtain ⟨h,e,_,_,_,b,t,_⟩ := pr
  rw [h,← b,← t]
  exact aux _ (fun d m => e ▸ m)
#print axioms driver_script
end P2775Temporal.Scan.FinalIntegration
