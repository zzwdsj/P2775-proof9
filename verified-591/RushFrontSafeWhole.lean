import RushFrontSafeRounds
import RushFrontSafeTables
namespace P2775Temporal.Scan.FinalIntegration.RushFrontSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {n K H i j B C : Nat} {rs cs : List Layer} {raw L : Calls}

def PartSafe (a : ForwardTables) (n K H : Nat) (v : Part) :=
  checked a n K H v ∧ SaveCover a n K H v ∧ ExactPart a n K H v ∧
  TrimCover a n K H v ∧ ScoreEvents a n K H v ∧ ScoreSteps a n K H v ∧
  TrialSafe a n v ∧ Emits a n K H v ∧ Replay a n K H v ∧
  ∀ e∈(expand a zeroed n K H v).filter isAdd, GoodAdd e

def front (j : Job T W) (a : ForwardTables) :=
  expand a zeroed T.vertices.length (a.count targets 1) (a.count holes 1)

def entry (j : Job T W) (a : ForwardTables) (d : StageData) : Log :=
  .tryRound d.1 d.2::(entries j.adj W.robot W.holes a d.2).1

def leave (j : Job T W) (d : StageData) : Log :=
  let r := j.attempt d.1 d.2
  if bestCost r.2<infCost ∨ r.1=infCost then exits r
  else exits r++retryOps T.vertices.length r.1

def stageOps (j : Job T W) (a : ForwardTables) (d : StageData) :=
  entry j a d++(segments j a d).flatMap (front j a)++leave j d

theorem all_stages (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    (driver j a zeroed).1=(roundsUsed j).flatMap (stageOps j a) := by
  rw [(driver_cut j u zeroed).1,flattenRounds,chunks,List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro d md
  simp only [Function.comp_apply,stageOps,entry,leave,front,(pass_projection j u zeroed md).1,
    List.cons_append]
#print axioms all_stages

theorem certified (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (d : StageData) (md : d∈roundsUsed j) (v : Part) (mv : v∈segments j a d) :
    PartSafe a T.vertices.length (a.count targets 1) (a.count holes 1) v := by
  have m : d∈order j a zeroed := by rw [order,(driver_cut j u zeroed).2]; exact md
  obtain ⟨s,t,_⟩ := all_parts j u d m v mv
  obtain ⟨ex,ev,_⟩ := (exact_front j u d m).2 v mv
  have ok := ((pass_projection j u zeroed md).2.2.2.2 v mv).1
  have lim := (bounds j).2 d md
  have tr : TrialSafe a T.vertices.length v :=
    trial_parts (treePlan j.va j.vs j.ns) j.hi d.1 (by decide : 0<1)
      (stage_bound j md) (fun _ => lim) v mv
  exact ⟨ok,s,ex,t,ev,score_steps ok ev,tr,emits ok,replay_pass j u m v mv,part_adds ex s⟩
#print axioms certified

-- Exact prefix and suffix identify the occurrence, even for repeated parts.
def FrontRun (j : Job T W) (a : ForwardTables) (pre post es : Log) :=
  let ds := roundsUsed j
  es=pre++ds.flatMap (stageOps j a)++post ∧
  FinishedRounds j {} (if 80≤T.vertices.length then .small else .last) ds ∧
  ds.length≤9 ∧ AllMoves es ∧
  (∀ d∈ds, Limits 0 d.1 d.2 ∧ ∀ v∈segments j a d,
    PartSafe a T.vertices.length (a.count targets 1) (a.count holes 1) v) ∧
  ∀ l d r p v q, ds=l++d::r → segments j a d=p++v::q →
    es=(pre++l.flatMap (stageOps j a)++entry j a d++p.flatMap (front j a))++
      front j a v++(q.flatMap (front j a)++leave j d++r.flatMap (stageOps j a)++post)

theorem front_run (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {pre post es : Log} (eq : es=pre++(driver j a zeroed).1++post)
    (run : Script 0 (tape es) (batches j) (trims j)) :
    FrontRun j a pre post es := by
  rw [all_stages j u] at eq
  refine ⟨eq,finish j,(bounds j).1,all_moves run,
    fun d md => ⟨(bounds j).2 d md,certified j u d md⟩,?_⟩
  intro l d r p v q rounds cut
  rw [eq,rounds,List.flatMap_append,List.flatMap_cons,stageOps,cut]
  simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc]
#print axioms front_run

def ForwardAudit (b : Board I W) (es : Log) (v : Int) (out : String) :=
  if f : W.holes W.robot=true then
    if (line I W).all W.holes then es=firstLog I W++[.output v out] ∧ tape es=[]
    else ∃ ne : W.robot≠I.t, LBSetup I W ∧
      FrontRun (b.job f ne) (I.tables (line I W) W.holes)
        (firstLog I W++setup I (line I W) W.holes) [.output v out] es
  else es=[.read "h[s]" W.robot 0,.output (-1) "No solution!\n"] ∧ tape es=[]

theorem audit (b : Board I W) {es : Log} {v : Int} {out : String}
    (run : Executes b zeroed es v out) : ForwardAudit b es v out := by
  have h := branch_eq b run
  have full := whole_capacity b run
  unfold ForwardAudit
  unfold FullDP at full
  unfold Branch at h
  dsimp only at h
  split
  · rename_i f
    rw [dif_pos f] at full h
    split
    · rename_i free
      rw [if_pos free] at full h
      exact ⟨h.1,full⟩
    · rename_i blocked
      rw [if_neg blocked] at full
      obtain ⟨ne,script,_⟩ := full
      obtain ⟨_,eq,_⟩ := enter_job b zeroed f (Bool.eq_false_iff.mpr blocked)
      refine ⟨ne,setup_lb b,front_run _ (I.located b.start (I.path_spec b.start) W.holes) ?_ script⟩
      rw [run.2.1,eq]; rfl
  · rename_i f
    rw [dif_neg f] at full h
    exact ⟨h.1,full⟩
#print axioms audit

theorem verified (b : Board I W) :
    ∃ es v out, Executes b zeroed es v out ∧ ExtendedAudit b es v out ∧ RunAudit b es v out ∧
      ForwardAudit b es v out ∧ b.finalCode zeroed=some v ∧ v=returnCode b.numeric ∧
      (∀ B, I.within W B ↔ ∃ c : Nat, v=(c:Int) ∧ c≤B) := by
  obtain ⟨es,v,out,r,e,u,_,eq,val,_,spec,_⟩ := verified_owners b
  exact ⟨es,v,out,r,e,u,audit b r,eq,val,spec⟩
#print axioms verified

end P2775Temporal.Scan.FinalIntegration.RushFrontSafe
