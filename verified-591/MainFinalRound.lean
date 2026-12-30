import UnifiedCppRun
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {T : RootedTree} {W : World} {I : InputTree} {a : ForwardTables}

def InputTree.tables (I : InputTree) (l : List Nat) (A : Holes) : ForwardTables :=
  ⟨I.n,l.length-1,cppLayer I.g (listLine l) I.n (l.length-1) A⟩

theorem InputTree.located (I : InputTree) {s : Nat} (hs : s<I.n)
    {l : List Nat} (hit : pathFrom I.g I.n I.t s=.hit l) (A : Holes) :
    Located (I.tables l A) I.tree.vertices.length 1 (rows I.tree s A) := by
  have d := (I.found_line hs hit).1
  refine ⟨List.length_range.symm,fun _ _ => rfl,?_,?_⟩
  · simp [InputTree.tables,rows,d,Nat.add_comm]
  · unfold tailLayers rows
    have e : (I.tables l A).D+1-1=I.tree.dep s := by simp [InputTree.tables,d]
    rw [e]
    apply List.map_congr_left
    intro k m
    have := List.mem_range'_1.mp m
    exact I.layer_at hs hit (by omega) A
#print axioms InputTree.located

def Job.liveRound (j : Job T W) (a : ForwardTables) (init : Option Label)
    (p : Trials) (B : Nat) (loc : Locations) (cur : Calls) :=
  let start := cur++j.adj.xorEntries W.robot W.holes B
  (treePlan j.va j.vs j.ns).liveRun a init a.n (a.count targets 1) (a.count holes 1)
    1 p start B loc

theorem Job.live_round (j : Job T W)
    (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) (init : Option Label)
    (p : Trials) {B : Nat} (bud : B≤infCost) :
    j.liveRound a init p B blank.loc []=some (closedRound (j.numericRound p B)) := by
  unfold Job.liveRound Job.numericRound
  simp only [List.nil_append,j.xor_entries,u.counts,u.size]
  exact (treePlan j.va j.vs j.ns).live_run (j.cpp_at B) u bud p init
#print axioms Job.live_round

-- A successful return carries no live calls or rows. Reuse the actual final
-- locations and cur on the retry. Outer none denotes illegal physical access.
def Job.livePlay (j : Job T W) (a : ForwardTables) (init : Option Label) :
    Nat → Trials → Nat → Locations → Calls → Option (Nat × Option Nat)
  | 0,_,_,_,_ => some (0,none)
  | fuel+1,p,B,loc,cur => do
    let z ← j.liveRound a init p B loc cur
    let r := z.result.1
    if bestCost r.2<infCost ∨ r.1=infCost then some (1,resultOf a.D r.2)
    else
      let next ← j.livePlay a init fuel z.result.2 (retryBudget a.n r.1) z.loc z.cur
      some (next.1+1,next.2)

theorem Job.live_play (j : Job T W)
    (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) (init : Option Label)
    (fuel : Nat) (p : Trials) (B : Nat) (bud : B≤infCost) :
    j.livePlay a init fuel p B blank.loc []=some (j.numericPlay fuel p B) := by
  have d : a.D=T.dep W.robot := by
    have l := u.stop
    simp only [rows,List.length_map,List.length_range'] at l
    omega
  induction fuel generalizing p B with
  | zero => rfl
  | succ k ih =>
    have next (v : Nat) : retryBudget T.vertices.length v≤infCost := by
      have := j.hi
      unfold retryBudget infCost
      repeat' first | omega | split
    rw [Job.livePlay,Job.numericPlay,j.live_round u init p bud]
    simp only [Option.bind_eq_bind,Option.some_bind,closedRound,u.size,d]
    split
    · rfl
    · rw [ih _ _ (next _)]
      rfl
#print axioms Job.live_play
end Scan
end P2775Temporal
