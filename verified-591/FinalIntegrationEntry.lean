import FinalIntegrationRates
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def paidPairs (j : Job T W) (a : ForwardTables) (B : Nat) (x : Ticket) :=
  if x.1>B then 0 else
    (payments.map fun r => (payments.map (pairCharge j a B x r)).sum).sum

def workRear (j : Job T W) (a : ForwardTables) (B : Nat) :=
  let b := baseSize j
  let raw := j.adj.seeds W.robot
  let ks := (traceKeys j a).filterMap (selected false)
  let attempted := attemptsM j a
  ((lifetime (b-1) 1).map debit).sum+prefixCharge b+(b+2)+3*((j.adj.g W.robot).length+1)+12+
    ((j.adj.kids W.robot).map (deepFee j)).sum+
    (raw.map (innerFee j)).sum+(ks.map (peerFee j)).sum+attempted.length+
    ((attempted.flatMap issued).map (ticketCharge j B)).sum

def entryCharge (j : Job T W) (a : ForwardTables) (p : PassData) :=
  let M := min ((j.adj.sideDepths W.holes W.robot).length+1+2) (a.count targets 1)+1
  3*(6*M*M)+6*(M+1)+7+keyTotal j p.2+workRear j a p.1+
    (((attemptsM j a).flatMap issued).map (paidPairs j a p.1)).sum

theorem entry_eq (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (p : PassData) (bud : p.1≤infCost) : entryCharge j a p=entryFee j p := by
  have len := (j.adj.base_perm j.vs j.ns j.ha).length_eq
  rw [List.length_append,List.length_map] at len
  change (j.adj.sideDepths W.holes W.robot).length+1=(rearPoints T W.robot W.holes).length at len
  have w : min ((j.adj.sideDepths W.holes W.robot).length+1+2) (a.count targets 1)+1=
      initWidth T W.robot W.holes := by rw [u.counts,len]; rfl
  have ticketsFee : (tickets j).map (ticketCharge j p.1)=(tickets j).map (ticketFee j p.1) :=
    List.map_congr_left fun _ m => (ticket_eq j m _).1
  have priceFee : (tickets j).map (paidPairs j a p.1)=(tickets j).map (allPairsFee j p.1) := by
    apply List.map_congr_left
    intro x m
    have h : pairCharge j a p.1 x=pairFee j p.1 x := by
      funext r z
      exact (pair_projection j u m bud r z).1
    simp only [paidPairs,allPairsFee,h]
  have pr (m : Nat) : prefixCharge m=prefixFee m := by
    simp only [prefixCharge,life_eq,debit,prefixFee]
  simp only [entryCharge,w,Nat.mul_assoc 6,workRear,life_eq,pr,(dispatched j u 0 0).2,
    (visits_eq j u).1,(visits_eq j u).2.1,ticketsFee,priceFee,entryFee,rearFee,m_exact]
#print axioms entry_eq

def sideCharge (j : Job T W) (a : ForwardTables) (i : Nat) :=
  let l := sideTrace j a i
  let cost := fun H => ((lifetime 0 (l.filterMap (depth H)).length).map debit).sum
  cost W.holes + cost (fun v => !W.holes v)

def setupCharge (j : Job T W) (a : ForwardTables) (parent : Nat) :=
  let s := ticks (dfs j.adj.g T.root (T.vertices.length+T.vertices.length) W.robot parent [])
  let l := (List.range (T.dep W.robot+1)).map (ascent T W.robot)
  let n := T.vertices.length
  3*graphSlots j+6*n+s.length+2*(lineVec s).moved+(lineVec s).size+
    ((allReads W.holes l).length+(l.all W.holes).toNat)+(backwards j a).length+
    ((List.range (T.dep W.robot+1)).reverse.map (sideCharge j a)).sum+
    12*(T.dep W.robot+2)+tableFee j+8

theorem setup_eq (j : Job T W) (a : ForwardTables) (parent : Nat) :
    setupCharge j a parent=setupFee j parent := by
  have e : (backwards j a).map tick=setupTicks j := by
    rw [backwards,List.map_flatMap,setupTicks]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun i h => (side_eq j a i (Nat.le_of_lt_succ (List.mem_range.mp
      (List.mem_reverse.mp h)))).1
  have le := congrArg List.length e
  rw [List.length_map] at le
  have lifeSide : (List.range (T.dep W.robot+1)).map (sideCharge j a)=
      (List.range (T.dep W.robot+1)).map (sideLife j) := by
    apply List.map_congr_left
    intro i m
    simp only [sideCharge,sideLife,life_eq,(side_eq j a i (Nat.le_of_lt_succ (List.mem_range.mp m))).2]
  have rev (xs : List Nat) : xs.reverse.sum=xs.sum := by
    induction xs <;> simp_all only [List.reverse_nil,List.reverse_cons,sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_comm]
  simp only [setupCharge,(dfs_eq ..).2,(all_eq ..).2.1,le,List.map_reverse,rev,
    lifeSide,setupFee,frontFee,searchLog,Nat.add_assoc]
#print axioms setup_eq

def totalCharge (j : Job T W) (a : ForwardTables) (parent : Nat) (ds : List StageData)
    (paths : Nat → ProbePath) :=
  setupCharge j a parent + ((bills ds paths).map (entryCharge j a)).sum+
    releaseFee (0,0) (ds.flatMap (sizes j a)) (ds.flatMap (retired j a))+
    (ds.map (metered j a)).sum

theorem total_eq (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (parent : Nat) (paths : Nat → ProbePath) :
    totalCharge j a parent (roundsUsed j) paths=ledger j a parent (roundsUsed j) paths := by
  have e : (bills (roundsUsed j) paths).map (entryCharge j a)=
      (bills (roundsUsed j) paths).map (entryFee j) := by
    apply List.map_congr_left
    intro p m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    have mem : d.1∈roundsUsed j := by
      have h := List.mem_map_of_mem (f:=Prod.fst) md
      simpa using h
    exact entry_eq j u _ (stage_bound j mem)
  have h : (roundsUsed j).map (metered j a)=(roundsUsed j).map (fees j a) :=
    List.map_congr_left fun _ m => metered_eq j u m
  rw [totalCharge,ledger,setup_eq,e,h]
#print axioms total_eq
end P2775Temporal.Scan.FinalIntegration
