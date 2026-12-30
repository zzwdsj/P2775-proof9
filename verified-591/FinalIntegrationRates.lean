import FinalIntegrationLifetime
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i B : Nat} {cs rs : List Layer} {L : Calls}

def kProbe (t : EntryState) (x T y : Nat) : TraceFinal.Run Bool :=
  let k := t.a+t.l-x
  ([.calc "K" [k,y,k+y],.test "K>T" (decide (k+y>T))],decide (k+y≤T))

def controlCharge (r : Layer) (T H : Nat) (t : EntryState) :=
  2+((List.range (t.need.toNat+1)).map fun d =>
    if (H:Int)-(t.need.toNat-d:Nat)<0 then 1 else
      4+((List.range (r.canStop+1)).map fun s =>
        2+((List.range (min t.a (1+s)+1)).map fun x =>
          2*(probes (kProbe t x T) (List.range (1+s+1))).length).sum).sum).sum

theorem controls_eq (r : Layer) (rs : List Layer) (t : EntryState) :
    controlCharge r (rs.map targets).sum (rs.map holes).sum t=controls r rs t := by
  have p (x s : Nat) :
      2*(probes (kProbe t x (rs.map targets).sum) (List.range (1+s+1))).length=
      yTests r rs t s x := by
    rw [(probe_eq "" _ (fun _ => []) _).2.1]
    simp only [kProbe,yTests]; omega
  simp only [controlCharge,controls,cppAvail,p]
#print axioms controls_eq

def prefixCharge (m : Nat) :=
  ((lifetime m 0).map debit).sum+debit (.sort m)+((lifetime 1 m).map debit).sum+(m+1)

def rate (a : ForwardTables) (n : Nat) : Part → Nat
  | .stop => 0
  | .last r _ l => prefixCharge r.side.length+2*l.length+4
  | .st i B r rs l =>
    let T := a.count targets (i+1)
    let H := a.count holes (i+1)
    let raw := commits (stationCode r T H l)
    prefixCharge r.side.length+4+(l.map fun x => controlCharge r T H x.1).sum+
      2*raw.length+(cppSaved B rs raw).length*saveCharge
  | .co i B _ cs rs l =>
    let on := decide (8≤cs.length ∧ 64≤l.length)
    let out := cppSaved B rs (cppCorridor i n B cs rs l)
    (cs.length+1)+((cs.takeWhile fun r => !r.realHole).length+1)+(cs.length+1)+
      (if on then 2*cacheSpace n cs.length else 0)+
      observedRequests a on i n B cs (fun _ => -1) (cppQueries i cs l)+out.length*saveCharge+
      3*(switchRow out).length+2

theorem rate_eq (q : LoopPlan rs) (f : CppAt n K H i rs L) (u : Located a n i rs)
    (bud : B≤infCost) (p : Trials) :
    ∀ v∈pieces a n i p q L B, rate a n v=charge n v := by
  have pr (m : Nat) : prefixCharge m=prefixFee m := by
    simp only [prefixCharge,life_eq,debit,prefixFee]
  induction q generalizing i L B p with
  | last =>
    rw [pieces]
    split <;> intro v m <;> obtain rfl := List.mem_singleton.mp m <;> simp [rate,charge,pr]
  | @station r tail g bit t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; rfl
    intro v m
    obtain ⟨eq,next⟩ := f.station g bit bud
    have loc := Located.next (cs:=[r]) (rs:=tail) u
    rcases List.mem_cons.mp m with rfl|m
    · simp only [rate,charge,stationFee,pr,station_raw,loc.station,eq]
      have lc : Located a n (i+1) tail := loc
      simp only [lc.counts,controls_eq]
    rw [eq] at m
    exact ih next loc bud p v m
  | @chain cs tail ne pl edge t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; rfl
    intro v m
    obtain ⟨eq,next,_⟩ := f.chain ne pl bud
    rcases List.mem_cons.mp m with rfl|m
    · have fee := batch_requests f u ne pl bud
      dsimp only at fee
      simp only [rate,charge,corridorFee,fee,eq,cached_calls (f.frame.flow f.tk f.hh) pl ne]
    have sc := f.scores ne pl edge bud u
    simp only [outputRows,scores_trim sc,List.nil_append,cpp_trim] at m
    rw [eq] at m
    split at m
    · rename_i lt
      exact ih (next.reduce _) u.next (Nat.le_trans (Nat.le_of_lt lt) bud) _ v m
    · exact ih next u.next bud p v m
#print axioms rate_eq

def metered (j : Job T W) (a : ForwardTables) (d : StageData) :=
  ((segments j a d).map (rate a T.vertices.length)).sum

theorem metered_eq (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {d : StageData} (m : d∈roundsUsed j) : metered j a d=fees j a d := by
  have bud := stage_bound j m
  unfold metered fees segments inputCalls
  rw [entries_val,j.entry_at u bud,j.xor_entries]
  apply congrArg List.sum
  apply List.map_congr_left
  exact rate_eq _ (j.cpp_at _) u bud _
#print axioms metered_eq
end P2775Temporal.Scan.FinalIntegration
