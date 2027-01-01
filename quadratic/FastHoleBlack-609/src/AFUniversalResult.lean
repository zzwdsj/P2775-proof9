import AFUniversalCut
namespace AFUniversalResult
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open AFUniversalCap AFUniversalCut AFUniversalKeys AFUniversalOptimal
open OptimalStrictChoice TeachingChoiceTrace TeachingOptFilter TeachingExactRow

theorem raw_actual {s rs u c} (g:AFSelection.Actual.RawTrace s rs u c):
    ActualTrace s (rs.map fun q=>(q.r,q.p,q.x)) c u:=by
  induction g with
  | nil s=>exact .nil _
  | cons legal tail ih=>exact .cons legal ih

theorem raw_layers (rs:List AFSelection.Actual.Raw):
    AFUniversalCut.layers (rs.map fun q=>(q.r,q.p,q.x))=rs.map AFSelection.Actual.Raw.r := by
  simp [AFUniversalCut.layers,List.map_map,Function.comp_def]

theorem split_strict {s u t ps qs}
    (p:LooseRun s ps u) (g:BlackCap.Run s (ps++qs) t):
    BlackCap.Run s ps u ∧ BlackCap.Run u qs t:=by
  induction p with
  | nil s=>exact ⟨.nil _,g⟩
  | cons legal rest ih=>
    cases g with
    | cons h rr=>
      obtain ⟨l,r⟩:=ih rr
      exact ⟨.cons h l,r⟩

theorem black_layers (rs:List (Layer×Pick×Int)):
    BlackCap.black (choices rs)=BlackCapBridge.black (AFUniversalCut.layers rs):=by
  induction rs with
  | nil=>rfl
  | cons q rs ih=>rcases q with ⟨r,p,x⟩;simp [choices,AFUniversalCut.layers,choice,BlackCap.black,BlackCapBridge.black,BlackCap.Choice.black] at *;omega

theorem state_valid {s u rs c} (a:ActualTrace s rs c u) (h:Valid s):Valid u:=by
  induction a with
  | nil=>exact h
  | cons legal tail ih=>exact ih (out_valid legal)

theorem hole_count {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    {a l b:Nat} {c cp cq:Int} {ps qs:List (Layer×Pick×Int)} {u t:State}
    (entry:AFBridge.Label.mk ⟨a,l,b⟩ c∈entranceLabels G W.robot W.holes)
    (pre:ActualTrace ⟨a,l,b⟩ ps cp u) (post:ActualTrace u qs cq t)
    (shape:AFUniversalCut.layers ps++AFUniversalCut.layers qs=Scan.rows T W.robot W.holes) (fin:Finished t):
    u.a+u.l≤(AFHoleGeometry.H T W.holes:Int)+(if G.kids W.robot=[] then 1 else 3) ∧
    u.b≤(AFHoleGeometry.H T W.holes:Int):=by
  classical
  obtain ⟨np,dp⟩:=actual_budget pre
  obtain ⟨nq,dq⟩:=actual_budget post
  have parts:=AFHoleGeometry.real_holes_partition vs ns va ha
  rw [←shape,AFHoleCap.budget_append] at parts
  have nonp:=AFHoleCap.budget_nonneg (AFUniversalCut.layers ps)
  have nonq:=AFHoleCap.budget_nonneg (AFUniversalCut.layers qs)
  obtain ⟨_,_,hb⟩:=fin
  unfold AFHoleCap.net at np
  by_cases hk:G.kids W.robot=[]
  · obtain ⟨aa,bb,ll⟩:=AFPhysicalHoleCap.leaf_input G vs ns va ha hk entry
    have rear:=AFPhysicalHoleCap.leaf_rear G vs ns ha hk
    unfold AFHoleGeometry.rearH at parts
    rw [rear] at parts
    simp [hk,aa,bb] at np ⊢
    omega
  · have h:=AFHoleCap.net_real_entry G a l b c entry (AFHoleGeometry.rear_positive vs ns va ha)
    unfold AFHoleGeometry.rearH at parts
    unfold AFHoleCap.net at h
    simp [hk]
    omega

theorem real_entry_optimal_cap {T:RootedTree} {W:World} (G:Scan.Adj T) {B:Nat}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    {pre post:List Layer} {e:AFPrice.Entry} {fee:Int}
    (shape:pre++post=Scan.rows T W.robot W.holes)
    (real:AFPricePhysical.RealEntry T W.robot W.holes pre e)
    (run:AFBridge.Run e.state post fee)
    (bound:e.cost+fee+T.dep W.robot≤(B:Int)) (opt:Opt T W B) :
    e.state.a.toNat+e.state.l.toNat≤OptimalCappedBudget.cap G W ∧
    e.state.b.toNat≤OptimalCappedBudget.cap G W := by
  classical
  obtain ⟨it,p,ps,c,off,hp,rp,hc⟩:=real
  obtain ⟨qs,t,hq,rq,fin⟩:=AFSelection.Actual.raw_from_run run
  let P:=ps.map fun q=>(q.r,q.p,q.x)
  let Q:=qs.map fun q=>(q.r,q.p,q.x)
  have ap:ActualTrace (initial it) P c e.state:=raw_actual rp
  have aq:ActualTrace e.state Q fee t:=raw_actual rq
  have all:=append_actual ap aq
  have shp:AFUniversalCut.layers P++AFUniversalCut.layers Q=Scan.rows T W.robot W.holes:=by
    dsimp [P,Q]
    rw [raw_layers,raw_layers,hp,hq,shape]
  have pairsh:(pairs (P++Q)).map Prod.fst=Scan.rows T W.robot W.holes:=by
    rw [layers_pairs]
    simpa [AFUniversalCut.layers,List.map_append] using shp
  have iv:Valid (initial it):=by unfold initial;split <;> exact norm_valid _
  obtain ⟨f,le,g⟩:=choice_greedy_complete (actual_choice_run all fin) iv (by simp [Dom])
  have bound':(p:Int)+f+T.dep W.robot≤(B:Int):=by omega
  have h:=all_greedy_high vs ns va ha off g pairsh bound' opt
  obtain ⟨w,st,fw⟩:=from_high g (TeachingRunBridge.exactSeed it p) (TeachingRunBridge.exactSeed_state it p) h
  have bRun:=strict_raw all st rfl
  have spl:choices (P++Q)=choices P++choices Q:=by simp [choices]
  rw [spl] at bRun
  obtain ⟨bp,bq⟩:=split_strict (actual_loose ap) bRun
  have z:BlackCapBridge.state t=BlackCap.zero:=by
    obtain ⟨a,l,b⟩:=fin
    simp [BlackCapBridge.state,BlackCap.zero,a,l,b]
  rw [z] at bq
  have gRun:=chosen_greedy_forget g
  change GreedyRun (initial it) ((pairs (P++Q)).map Prod.fst) f at gRun
  rw [pairsh] at gRun
  obtain ⟨a,l,b,ec,eq,entry,exactCost⟩:=OptimalBlackCap.best_same_entry G vs ns va ha off gRun bound' opt
  rw [eq] at ap bp
  have bb:=AFHoleCap.real_entry_bound G a l b ec entry
  have valid := state_valid ap (by simp [Valid])
  obtain ⟨k,_,gg⟩:=greedy_complete run valid (by simp [Dom])
  have capN:=OptimalBlackCap.suffix_capacity vs va shape gg
  have hole:=hole_count G vs ns va ha entry ap aq shp fin
  have bl:BlackCap.black (choices P)+BlackCap.black (choices Q)=(OptimalBlackCap.blackTotal T W:Int):=by
    rw [black_layers,black_layers,←OptimalBlackCap.black_append,shp]
    unfold OptimalBlackCap.blackTotal
    have en:(0:Int)≤BlackCapBridge.black (Scan.rows T W.robot W.holes):=by
      rw [←shp,OptimalBlackCap.black_append,←black_layers,←black_layers]
      have b1:BlackCap.Well (BlackCapBridge.state (⟨a,l,b⟩:State)):=by simp [BlackCap.Well,BlackCapBridge.state]
      obtain ⟨hu,hp,_,_,_,_,_,_,_⟩:=BlackCap.book bp b1
      obtain ⟨_,hq,_,_,_,_,_,_,_⟩:=BlackCap.book bq hu
      omega
    omega
  have well:BlackCap.Well (BlackCapBridge.state (⟨a,l,b⟩:State)):=by simp [BlackCap.Well,BlackCapBridge.state]
  unfold OptimalCappedBudget.cap OptimalCappedBudget.leafFlag OptimalBlackCap.M
  unfold Valid at valid
  unfold key at capN
  by_cases hk:G.kids W.robot=[]
  · have eb: b=0:=(AFPhysicalHoleCap.leaf_input G vs ns va ha hk entry).2.1
    have hB:=BlackCap.leaf_start_cap bp bq well (by simp [BlackCapBridge.state,eb])
    simp [BlackCapBridge.state,BlackCap.State.k] at hB
    simp [hk] at hole ⊢
    omega
  · have hB:=BlackCap.arbitrary_start_cap bp bq well (by simp [BlackCapBridge.state];omega)
    simp [BlackCapBridge.state,BlackCap.State.k] at hB
    simp [hk] at hole ⊢
    omega

#print axioms real_entry_optimal_cap
#print axioms hole_count
end AFUniversalResult

