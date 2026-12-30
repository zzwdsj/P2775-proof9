import UnifiedCppTrim
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {a : ForwardTables} {n i K H B : Nat} {rs : List Layer} {L : Calls}

abbrev NumericResult := (Nat × List Nat) × Trials
structure RoundEnd where
  result : NumericResult
  loc : Locations
  cur : Calls

def closedRound (z : NumericResult) : RoundEnd := ⟨z,blank.loc,[]⟩

-- none denotes a failed physical read/write. An empty answer is a successful run.
def LoopPlan.liveRun (a : ForwardTables) (init : Option Label) (n K H i : Nat)
    (p : Trials) {rs : List Layer} (q : LoopPlan rs) (L : Calls) (B : Nat)
    (loc : Locations) : Option RoundEnd :=
  if L.isEmpty then some ⟨((B,[]),p),loc,[]⟩ else
  match q with
  | .last (r:=r) _ => some ⟨((B,cppTerminal r B L),p),loc,[]⟩
  | .station (r:=r) _ _ t => do
    let z ← stationLive a init K H i B r loc L
    t.liveRun a init n K H (i+1) p z.1 B z.2
  | .chain (cs:=cs) (rs:=tail) _ _ _ t => do
    let seg := cppSpan (cs++tail)
    let z ← chainLive a init K H i n B seg loc L
    let C := limitAt a i n p seg z.1 B
    if C<B then
      t.liveRun a init n K H (i+seg.length) (updateTrials p B C)
        (trimLive a (i+seg.length-1) C [] [] z.1) C z.2
    else t.liveRun a init n K H (i+seg.length) p z.1 B z.2

theorem LoopPlan.live_run (q : LoopPlan rs) (f : CppAt n K H i rs L)
    (u : Located a n i rs) (bud : B≤infCost) (p : Trials) (init : Option Label) :
    q.liveRun a init n K H i p L B blank.loc=some (closedRound (q.cppRun n i p L B)) := by
  induction q generalizing i L B p with
  | @last r h =>
    cases L <;> rw [LoopPlan.liveRun,LoopPlan.cppRun] <;> rfl
  | @station r tail g bit q ih =>
    cases L with
    | nil => rw [LoopPlan.liveRun,LoopPlan.cppRun]; rfl
    | cons x xs =>
      obtain ⟨eq,next⟩ := f.station g bit bud
      have v := Located.next (cs:=[r]) (rs:=tail) u
      simp only [LoopPlan.liveRun,LoopPlan.cppRun,List.isEmpty_cons,Bool.false_eq_true,if_false,
        f.station_live g bit bud u init,Option.bind_eq_bind,Option.some_bind,eq]
      exact ih next v bud p
  | @chain cs tail ne pl edge q ih =>
    cases L with
    | nil => rw [LoopPlan.liveRun,LoopPlan.cppRun]; rfl
    | cons x xs =>
      obtain ⟨eq,next,_⟩ := f.chain ne pl bud
      have sc := f.scores ne pl edge bud u
      have v := u.next
      simp only [LoopPlan.liveRun,LoopPlan.cppRun,List.isEmpty_cons,Bool.false_eq_true,if_false,
        (cpp_span pl edge).1,f.chain_live ne pl bud u init,Option.bind_eq_bind,Option.some_bind,
        scores_limit sc,scores_trim sc,List.nil_append]
      rw [eq]
      split
      · rename_i lt
        rw [cpp_trim]
        exact ih (next.reduce _) v (Nat.le_trans (Nat.le_of_lt lt) bud) _
      · exact ih next v bud p
#print axioms LoopPlan.live_run
end Scan
end P2775Temporal
