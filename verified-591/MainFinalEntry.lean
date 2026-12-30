import MainFinalGrid
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {T : RootedTree} {W : World} {a : ForwardTables} {B : Nat}

def Adj.entryAt (G : Adj T) (s : Nat) (A : Holes) (a : ForwardTables) (B : Nat) :=
  let base := G.sideDepths A s ++ [0]
  let M := min ((G.sideDepths A s).length+1+2) (a.count targets 1)+1
  let seeds := (if 3≤(G.g s).length then (G.kids s).map Seed.child ++
    (if T.par s≠T.root then (G.kids s).map Seed.probe else []) else []) ++ G.cppDeep s
  let canProbe := fun z => match z with
    | Seed.probe _ => A (T.par s) || decide (0<a.count holes 1)
    | _ => true
  let kept := firstOnly (G.seenKey A) [] (seeds.filter canProbe)
  let pay := fun x : Ticket => if x.1>B then [] else G.atPayments s A a M B x.2
  readInit M ((directCalls base).filter (offerAt M (a.count holes 1) B) ++
    kept.flatMap fun z => (G.countedTickets s A z).flatMap pay)

theorem Job.entry_at (j : Job T W)
    (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) (bud : B≤infCost) :
    j.adj.entryAt W.robot W.holes a B=j.adj.xorEntries W.robot W.holes B := by
  have len := (j.adj.base_perm j.vs j.ns j.ha).length_eq
  rw [List.length_append,List.length_map] at len
  change (j.adj.sideDepths W.holes W.robot).length+1=(rearPoints T W.robot W.holes).length at len
  have w : min ((j.adj.sideDepths W.holes W.robot).length+1+2)
      ((rows T W.robot W.holes).map targets).sum+1=initWidth T W.robot W.holes := by
    rw [len]; rfl
  have direct (M : Nat) :
      offerAt M ((rows T W.robot W.holes).map holes).sum B=
        checkOffer M B (rows T W.robot W.holes) true := by
    funext x; simp [offerAt,checkOffer]
  have probe : (fun z => match z with
    | Seed.probe _ => W.holes (T.par W.robot) || decide (0<((rows T W.robot W.holes).map holes).sum)
    | _ => true)=probeGuard T W.robot W.holes := by
    funext z; cases z <;> rfl
  simp only [Adj.entryAt,Adj.xorEntries,u.counts,w,direct,probe,j.at_payments u bud,Adj.process]
  rfl
#print axioms Job.entry_at

def Job.fullRound (j : Job T W) (a : ForwardTables) (init : Option Label)
    (p : Trials) (B : Nat) (loc : Locations) (cur : Calls) :=
  (treePlan j.va j.vs j.ns).liveRun a init a.n (a.count targets 1) (a.count holes 1)
    1 p (cur++j.adj.entryAt W.robot W.holes a B) B loc

theorem Job.full_round (j : Job T W)
    (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) (init : Option Label)
    (p : Trials) (bud : B≤infCost) :
    j.fullRound a init p B blank.loc []=some (closedRound
      (j.attempt p B,updateTrials p B (j.attempt p B).1)) := by
  rw [Job.fullRound,j.entry_at u bud,← j.numeric_round p bud]
  exact j.live_round u init p bud
#print axioms Job.full_round
end Scan
end P2775Temporal
