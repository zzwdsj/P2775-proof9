import FriendFork
import ProgramSpec
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
def friendBill (n : Nat) {rs : List Layer} (q : LoopPlan rs) : Nat → Nat
  | 0 => 0
  | fuel+1 => match q with
    | .last (r:=r) _ => stationCharge (n*n) r.side.length
    | .station (r:=r) _ _ tail => stationCharge (n*n) r.side.length + friendBill n tail fuel
    | .chain (cs:=cs) _ _ _ tail => chainCharge n cs.length + friendBill n tail fuel

theorem friend_charges (n : Nat) {rs : List Layer} (q : LoopPlan rs) (fuel : Nat) :
    Charges n rs (friendBill n q fuel) := by
  induction q generalizing fuel with
  | last => cases fuel with
    | zero => exact .halt
    | succ => exact .single .halt
  | station _ _ _ ih => cases fuel with
    | zero => exact .halt
    | succ k => exact .single (ih k)
  | chain ne _ _ _ ih => cases fuel with
    | zero => exact .halt
    | succ k => exact .chain ne (ih k)
#print axioms friend_charges

variable {W : World}
def Job.rearFork (j : Job T W) (a : Nat) :=
  j.adj.firstFork (T.vertices.length+1-T.dep a) [] a

theorem Job.friend_cost (j : Job T W) (blocks : List Nat)
    (runs : blocks.length=j.solve.1) :
    let n := T.vertices.length
    let xs := j.adj.kids W.robot
    let fork := fun a => (j.rearFork a).node
    let kids := fun a => (j.rearFork a).ys
    let pairs := 2*visitsAt T W.robot xs+(xs.map (fun a => visitsAt T (fork a) (kids a))).sum
    let rear := rearCharge n (2+xs.length) (2*xs.length+(xs.flatMap kids).length) pairs
    let bills := blocks.map (friendBill n (treePlan j.va j.vs j.ns))
    preprocessing n+bills.length*rear+bills.sum≤10000000*(n*n)*n ∧ peakCells n≤500*(n*n) := by
  intro n xs fork kids pairs rear bills
  have ok (a) (m : a∈xs) : ChildList T (fork a) (kids a) ∧
      ∀ y∈kids a, branchVertices T (fork a) y ⊆ branchVertices T W.robot a := by
    obtain ⟨va,ca⟩ := (j.adj.kid j.vs j.ns).mp m
    exact j.adj.firstFork_ok (l:=[]) (tail:=[]) j.vs va (.first j.ns ca)
      (.cons (child_edge T j.vs va ca) (.nil _)) rfl
  apply tree_cost (j.adj.child_list j.vs) fork kids (fun a m => (ok a m).1)
    (fun a m => (ok a m).2) j.va (bills:=bills)
  · intro c mc
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mc
    exact friend_charges _ _ _
  · unfold bills
    rw [List.length_map,runs,Job.solve]
    split
    · rename_i large
      exact .inr ⟨large,j.hi,(j.driver_spec large 9 {} .small (by decide) (by decide) (by decide)).1⟩
    · left
      rw [Job.driver]
      dsimp only
      split <;> rfl
#print axioms Job.friend_cost
end Scan
end P2775Temporal
