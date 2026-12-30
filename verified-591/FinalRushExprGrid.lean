import FinalRushExprRoute
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

variable {P Q : Log → Prop}

theorem weaken {c : Code} (h : Checked P M H D B c) (sub : ∀ l, P l → Q l) :
    Checked Q M H D B c := by
  induction h with
  | empty => exact .empty
  | block h => exact .block (sub _ h)
  | put x h => exact .put x h
  | cat _ _ l r => exact .cat l r

-- A failed probe has no body and no exhaustion event.
theorem loops (tag : String) (test : Nat → TraceFinal.Run Bool) (body : Nat → Code)
    (xs : List Nat) (last : P [.test tag false])
    (h : ∀ x∈xs, P (.test tag true::(test x).1) ∧
      ((test x).2=true → Checked P M H D B (body x))) :
    Checked P M H D B (loop tag test body xs) := by
  induction xs with
  | nil => exact .block last
  | cons x xs ih =>
    obtain ⟨g,b⟩ := h x (.head _)
    rw [loop]
    refine .cat (.block g) ?_
    dsimp only
    split
    · rename_i ok
      exact .cat (b ok) (ih fun y m => h y (.tail _ m))
    · exact .empty

def probeOps (T : RootedTree) (W : World) (f : Bool) : Log :=
  [.test "probe" f] ++ if f then [.read "h[w]" (T.par W.robot) (W.holes (T.par W.robot)).toNat] else []

def Routes (v : Bins) (d : Nat) (r z : Pay) :=
  let k := payCounts r z
  ReadTail v.G k.cg d ∧ ReadTail v.S k.cs 0 ∧ ReadTail v.Y k.cy d ∧
  Machine ((d:Int)+1) ∧ PushTrace (route v d r z)

inductive PayLog (j : Job T W) (a : ForwardTables) (M B : Nat) : Log → Prop where
  | bothAt {x : Ticket} : x∈tickets j → x.1≤B →
      AllIn (RushRearSafe.Buf (PairVec (atTicket j x) x.2.m))
        (both (atTicket j x) x.2.m x.2.g x.1).1 →
      (both (atTicket j x) x.2.m x.2.g x.1).2.1=x.2.base →
      PayLog j a M B ((both (atTicket j x) x.2.m x.2.g x.1).1++[.ticket x])
  | allowed {x r z} : x∈tickets j → PaymentSafe j a x → PairChecked j a B x r z →
      PayLog j a M B (firstGuard j x r z).1
  | fit {x r z} : (firstGuard j x r z).2=true → PairChecked j a B x r z →
      PayLog j a M B (fitsTest (actualBins j x) r z).1
  | priced {x r z} : (firstGuard j x r z).2=true → (fitsTest (actualBins j x) r z).2=true →
      PaySafe (actualBins j x) (x.2.h-1) x.2.base r z →
      AllIn (RushRearSafe.Buf (PriceVec (actualBins j x)))
        (price (actualBins j x) (x.2.h-1) x.2.base r z).1 →
      ((observedGrid j x r z).price:Int)=(price (actualBins j x) (x.2.h-1) x.2.base r z).2 →
      PayLog j a M B (price (actualBins j x) (x.2.h-1) x.2.base r z).1
  | budget {q : Grid} : GridSafe a (rows T W.robot W.holes) M q → Machine ((q.price:Int)+q.c) →
      PayLog j a M B [.calc "price+c" [q.price,q.c,q.price+q.c],.test ">budget" (decide (q.price+q.c>B))]
  | build {x r z} : (observedGrid j x r z).price+(observedGrid j x r z).c≤B →
      Routes (actualBins j x) (x.2.h-1) r z →
      PrefixSteps (observedGrid j x r z).ready → PrefixSteps (observedGrid j x r z).locked →
      AllIn (RushRearSafe.Buf (fun _ _ => False)) (prefixOps "A" (observedGrid j x r z).ready) →
      AllIn (RushRearSafe.Buf (fun _ _ => False)) (prefixOps "L" (observedGrid j x r z).locked) →
      PayLog j a M B (routeOps (route (actualBins j x) (x.2.h-1) r z) 0 0 ++
        prefixOps "A" (observedGrid j x r z).ready ++ prefixOps "L" (observedGrid j x r z).locked)
  | aTest {q : Grid} {k} : k∈q.as → AllIn (Guard a q) (outer q M B k).1 →
      PayLog j a M B (.test "a<len(A)" true::(outer q M B k).1)
  | lTest {q : Grid} {k l} : k∈q.as → (outer q M B k).2=true → l∈q.ls →
      Machine ((k:Int)+l) → AllIn (Guard a q) (inner q a M B k l).1 →
      PayLog j a M B (.test "l<len(L)" true::(inner q a M B k l).1)
  | need {q : Grid} {k l f} : (inner q a M B k l).2=true →
      q.need=(f && !W.holes (T.par W.robot)) → Index (T.par W.robot) T.vertices.length →
      PayLog j a M B (probeOps T W f)
  | endA : PayLog j a M B [.test "a<len(A)" false]
  | endL : PayLog j a M B [.test "l<len(L)" false]
  | endZ : PayLog j a M B [.test "z<=NONE" false]
  | endR : PayLog j a M B [.test "r<=NONE" false,.vector "yy" .drop,.vector "gg" .drop]

theorem bound_grid (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {x : Ticket} (mx : x∈tickets j) {f : Bool} (need : x.2.need=(f && !W.holes (T.par W.robot)))
    (idx : Index (T.par W.robot) T.vertices.length) (bud : B≤infCost) (r z : Pay)
    (pc : PairChecked j a B x r z) :
    let M := initWidth T W.robot W.holes
    Checked (PayLog j a M B) M (a.count holes 1) a.D B
      (TraceFinal.payment a M B (atTicket j x).sizeG
        (j.adj.otherSize W.holes W.robot x.2.y (x.2.h-1))
        (x.2.h-1) x.2.base (actualBins j x) r z x.2.need (probeOps T W f)) := by
  intro M
  let q := observedGrid j x r z
  let v := actualBins j x
  let d := x.2.h-1
  have safe := actual_pay j u mx
  rw [← (RushOwners.pair_exact j a M B x (probeOps T W f) r z).1]
  unfold RushOwners.pairBlocks
  dsimp only
  rw [List.flatMap_cons]
  refine .cat (.block (.allowed mx safe pc)) ?_
  split
  case isFalse => exact .empty
  rename_i ok
  rw [List.flatMap_cons]
  refine .cat (.block (.fit ok pc)) ?_
  split
  case isFalse => exact .empty
  rename_i fit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,checks⟩ := pc
  obtain ⟨_,_,ps,priceOK,add,ap,lp,cells⟩ := checks ok fit
  have gs := ((pair_projection j u mx bud r z).2.2 ok fit).2.2.2.2.2.2
  have nonneg : 0≤cppParking v d x.2.base r z := ps.2.2.2.2.2.2.2.2.1
  have eq : (q.price:Int)=(price v d x.2.base r z).2 := by
    change ((price v d x.2.base r z).2.toNat:Int)=_
    rw [price_val]; omega
  rw [List.flatMap_cons,(RushOwners.grid_exact ..).1]
  refine .cat (.block (.priced ok fit ps priceOK eq)) ?_
  rw [grid]
  refine .cat (.block (.budget gs add)) ?_
  split
  case isTrue => exact .empty
  rename_i go
  have hd : d≤999 := safe.2.2.1
  have routes : Routes v d r z :=
    ⟨tail_reads ps.1,tail_reads ps.2.1,tail_reads ps.2.2.1,by unfold Machine; omega,
      push_trace gs.1 gs.2.1⟩
  refine .cat (.block (.build (Nat.le_of_not_gt go) routes (prefix_steps gs.1)
    (prefix_steps gs.2.1) ap lp)) ?_
  apply loops _ _ _ _ PayLog.endA
  intro k mk
  obtain ⟨ko,kl⟩ := cells k mk
  refine ⟨.aTest mk ko,?_⟩
  intro good
  apply loops _ _ _ _ PayLog.endL
  intro l ml
  obtain ⟨sum,li,offerOK⟩ := kl l ml
  exact ⟨.lTest mk good ml sum li,fun pass =>
    .cat (.block (.need pass need idx)) (.put _ offerOK)⟩
#print axioms weaken
#print axioms loops
#print axioms bound_grid
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
