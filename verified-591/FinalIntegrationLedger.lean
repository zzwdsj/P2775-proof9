import FinalIntegrationPoints
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def inputCalls (j : Job T W) (a : ForwardTables) (d : StageData) :=
  (entries j.adj W.robot W.holes a d.2).2
def segments (j : Job T W) (a : ForwardTables) (d : StageData) :=
  pieces a T.vertices.length 1 d.1 (treePlan j.va j.vs j.ns) (inputCalls j a d) d.2
def sizes (j : Job T W) (a : ForwardTables) (d : StageData) : List Phys.Batch :=
  (0,(inputCalls j a d).length)::(segments j a d).filterMap
    (batchOf T.vertices.length (a.count targets 1) (a.count holes 1))
def retired (j : Job T W) (a : ForwardTables) (d : StageData) :=
  0::(segments j a d).filterMap (trimOf a T.vertices.length)
def fees (j : Job T W) (a : ForwardTables) (d : StageData) :=
  ((segments j a d).map (charge T.vertices.length)).sum

theorem stage_bound (j : Job T W) {d : StageData} (m : d∈roundsUsed j) : d.2≤infCost := by
  have aux (k : Nat) (p : Trials) (s : Phase) (h : d∈Phys.stages j k p s) :
      d.2≤infCost := by
    induction k generalizing p s with
    | zero => contradiction
    | succ k ih =>
      rw [Phys.stages] at h
      rcases List.mem_cons.mp h with rfl|h
      · have := j.hi
        cases s <;> simp [phaseBudget,infCost] <;> omega
      split at h
      · contradiction
      · exact ih _ _ h
  unfold roundsUsed at m
  split at m <;> exact aux _ _ _ m
#print axioms stage_bound

theorem pass_projection (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (init : Option Label) {d : StageData} (m : d∈roundsUsed j) :
    let n := T.vertices.length
    let K := a.count targets 1
    let H := a.count holes 1
    let t := segments j a d
    let e := entries j.adj W.robot W.holes a d.2
    let r := j.attempt d.1 d.2
    bodyLog j a init d=e.1++t.flatMap (expand a init n K H)++
      (if bestCost r.2<infCost ∨ r.1=infCost then exits r else exits r++retryOps n r.1) ∧
    sizes j a d=stageBatches j d ∧ retired j a d=0::(passForward j d).2 ∧
    fees j a d=(passForward j d).1 ∧
    ∀ v∈t, checked a n K H v ∧ LocalSpace j (locals n v) := by
  intro n K H t e r
  have bud := stage_bound j m
  have entry : inputCalls j a d=j.adj.start W.robot W.holes d.2 := by
    rw [inputCalls,entries_val,j.entry_at u bud,j.xor_entries]
  have f : CppAt n K H 1 (rows T W.robot W.holes) (inputCalls j a d) := by
    unfold K H
    rw [entry,u.counts,u.counts]
    exact j.cpp_at _
  let q := treePlan j.va j.vs j.ns
  have run := (round_val j a init d.1 d.2 blank.loc []).trans (j.full_round u init d.1 bud)
  simp only [TraceFinal.round,pre,List.nil_append,u.size] at run
  have ex := expand_eq q f u bud d.1 init
  obtain ⟨b,c,g⟩ := matches_eq q f u bud d.1 d.1 (fun _ => rfl)
  refine ⟨?_,?_,?_,?_,pointwise j q f u bud d.1 [] rfl⟩
  · unfold bodyLog t segments
    rw [ex]
    simp only [e,inputCalls,u.size,run,closedRound,n,r,K,H,q]
  · unfold sizes segments stageBatches passBatches
    rw [b,entry,j.adj.counted_entries j.vs j.ns,j.adj.entries_eq j.vs j.ns j.va j.ha]
    simp only [K,H,u.counts]; rfl
  · unfold retired segments passForward
    rw [c,entry,j.adj.counted_entries j.vs j.ns,j.adj.entries_eq j.vs j.ns j.va j.ha]
  · unfold fees segments passForward
    rw [g,entry,j.adj.counted_entries j.vs j.ns,j.adj.entries_eq j.vs j.ns j.va j.ha]
#print axioms pass_projection

def order (j : Job T W) (a : ForwardTables) (init : Option Label) :=
  (chunks j a init (roundsUsed j)).map Prod.fst

def bills (ds : List StageData) (paths : Nat → ProbePath) : List PassData :=
  ds.zipIdx.map fun d => (d.1.2,paths d.2)

def ledger (j : Job T W) (a : ForwardTables) (parent : Nat) (ds : List StageData)
    (paths : Nat → ProbePath) :=
  setupFee j parent + ((bills ds paths).map (entryFee j)).sum +
    releaseFee (0,0) (ds.flatMap (sizes j a)) (ds.flatMap (retired j a)) +
    (ds.map (fees j a)).sum

theorem global_projection (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (init : Option Label) (parent : Nat) (paths : Nat → ProbePath)
    (contract : ∀ k, KeptPath j (paths k)) :
    let ds := order j a init
    let n := T.vertices.length
    SourcePasses j (bills ds paths) ∧ ds.flatMap (sizes j a)=batches j ∧
    ds.flatMap (retired j a)=trims j ∧ (ds.map (fees j a)).sum=frontBlocks j ∧
    ledger j a parent ds paths=sourceCost j parent (bills ds paths) ∧
    ledger j a parent ds paths≤1441296000*(n*n)*n ∧
    ∀ d∈ds, ∀ v∈segments j a d, ∀ s, Storage j s →
      resident j+locals n v+s≤1572*(n*n) := by
  intro ds n
  have e : ds=roundsUsed j := (driver_cut j u init).2
  rw [e]
  have obs : SourcePasses j (bills (roundsUsed j) paths) := logged_passes j paths contract
  have b : (roundsUsed j).flatMap (sizes j a)=batches j := by
    rw [← (rounds_eq j).2.1]
    apply congrArg List.flatten
    exact List.map_congr_left fun _ m => (pass_projection j u init m).2.1
  have t : (roundsUsed j).flatMap (retired j a)=trims j := by
    apply congrArg List.flatten
    exact List.map_congr_left fun _ m => (pass_projection j u init m).2.2.1
  have g : ((roundsUsed j).map (fees j a)).sum=frontBlocks j := by
    apply congrArg List.sum
    exact List.map_congr_left fun _ m => (pass_projection j u init m).2.2.2.1
  have h := source_certificate j parent _ obs
  refine ⟨obs,b,t,g,?_,?_,?_⟩
  · rw [ledger,b,t,g]; rfl
  · rw [ledger,b,t,g]; exact h.1
  · intro d m v mv s st
    exact (h.2.2 _ _ ((pass_projection j u init m).2.2.2.2 v mv).2 st).2
#print axioms global_projection
end P2775Temporal.Scan.FinalIntegration
