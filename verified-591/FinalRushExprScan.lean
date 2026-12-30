import FinalRushExprGrid
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

variable {d : StageData}

theorem pairs (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (hd : a.D<1000) (md : d∈roundsUsed j) {x : Ticket} (mx : x∈tickets j) (lo : x.1≤d.2)
    {f : Bool} (need : x.2.need=(f && !W.holes (T.par W.robot)))
    (idx : Index (T.par W.robot) T.vertices.length)
    (adj : AllIn (RushRearSafe.Buf (PairVec (atTicket j x) x.2.m))
        (both (atTicket j x) x.2.m x.2.g x.1).1) :
    let M := initWidth T W.robot W.holes
    Checked (PayLog j a M d.2) M (a.count holes 1) a.D d.2
      (payPairs j.adj W.robot W.holes a M d.2 f x) := by
  intro M
  unfold payPairs
  refine .cat (.cat (.block (.bothAt mx lo adj (ticket_values j mx).1)) ?_) (.block .endR)
  apply join
  intro r mr
  refine .cat ?_ (.block .endZ)
  apply join
  intro z mz
  exact bound_grid j u mx need idx (stage_bound j md) r z (pair_checked j u hd md mx r z)

def amountOps (f : Fork) (m B : Nat) : Log :=
  let diff := (m:Int)-f.b.y0
  let cost := f.walk+diff.natAbs
  [.calc "2*(d+1+probe)+chainCost+abs" [f.d+1,f.d+1+f.probe.toNat,
      2*(f.d+1+f.probe.toNat),f.walk,diff,diff.natAbs,cost],
    .test "cost>budget" (decide (cost>B))]

inductive ScanLog (j : Job T W) (a : ForwardTables) (M B : Nat) : Log → Prop where
  | paid {l} : PayLog j a M B l → ScanLog j a M B l
  | y0 {f : Fork} : ForkSafe f.b f.blocked → Machine ((f.b.yf.length:Int)+f.b.bit.toNat) →
      ScanLog j a M B [.calc "y0" [f.b.yf.length,f.b.bit.toNat,f.b.y0]]
  | guard {f m} : (f,m)∈attemptsM j a → m∈List.range' 1 f.b.sizeY →
      Machine ((f.b.y0:Int)+f.b.gf.length) → Machine ((f.b.y0:Int)+f.b.gf.length-f.blocked) →
      Machine (f.remain m) → Machine ((m:Int)+1) → Machine ((f.b.sizeY:Int)+1) →
      ScanLog j a M B (.test "m<=size+1" true::(mTest f m).1)
  | cost {f : Fork} {m} : (f,m)∈attemptsM j a → (mTest f m).2=true →
      ((f.remain m).toNat:Int)=f.remain m →
      Machine (f.d+1 : Int) → Machine ((f.d:Int)+1+f.probe.toNat) →
      Machine (2*((f.d:Int)+1+f.probe.toNat)) → Machine f.walk →
      Machine ((m:Int)-f.b.y0) → Machine (-((m:Int)-f.b.y0)) →
      Machine (((m:Int)-f.b.y0).natAbs:Int) → Machine (candidate f m).1 →
      ScanLog j a M B (amountOps f m B)
  | done : ScanLog j a M B [.test "m<=size+1" false]

theorem scan_at (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (hd : a.D<1000) (md : d∈roundsUsed j) (idx : Index (T.par W.robot) T.vertices.length)
    {z : Seed} (mz : z∈kept j a) :
    let M := initWidth T W.robot W.holes
    Checked (ScanLog j a M d.2) M (a.count holes 1) a.D d.2
      (atSeed j.adj W.robot W.holes a M d.2 z) := by
  intro M
  let f := forkFor j.adj W.robot W.holes z
  have raw := (first_only (j.adj.seenKey W.holes) [] (actualSeeds j a)).1 mz
  rw [raw_eq j u] at raw
  have seed := (List.mem_filter.mp raw).1
  have fs : ForkSafe f.b f.blocked := by
    have h := actual_seed j seed
    cases z with
    | child | probe => exact h
    | deep => exact h.1
  have price0 : Machine ((f.b.yf.length:Int)+f.b.bit.toNat) := by
    have cap := fs.1
    unfold Vectors.sizeY at cap
    have bit : f.b.bit.toNat≤1 := by cases f.b.bit <;> decide
    unfold Machine; omega
  unfold atSeed TraceFinal.scan
  refine .cat (.cat (.block (.y0 fs price0)) ?_) (.block .done)
  apply join
  intro m mm
  have mem : (f,m)∈attemptsM j a := List.mem_flatMap.mpr ⟨z,mz,List.mem_map.mpr ⟨m,mm,rfl⟩⟩
  obtain ⟨p,q,g,inc,diff,_,pass⟩ := test_safe j u mem d.2 (fun _ => [])
  obtain ⟨_,sz,_,ok⟩ := attempt_ops j u mem d.2
  rw [mCode]
  refine .cat (.block (.guard mem mm p q g inc sz)) ?_
  dsimp only
  split
  case isFalse => exact .empty
  rename_i legal
  obtain ⟨a1,a2,a3,a4,a5,a6,_,adj⟩ := ok legal
  have mg := (m_ranges f mm legal).2.2.2
  have abs := (fs.2.2.2 m mm).2.2.1
  refine .cat (.block (.cost mem legal mg a1 a2 a3 a4 diff a5 abs a6)) ?_
  split
  case isTrue => exact .empty
  rename_i budget
  let x := candidate f m
  have need : x.2.need=(f.probe && !W.holes (T.par W.robot)) := by
    change f.need=_
    unfold f
    cases z <;> rfl
  have e : atTicket j x=f.b := by
    change j.adj.vectors W.holes (ascent T f.y 1) f.y=f.b
    have y : f.y=tip z := by unfold f; cases z <;> rfl
    rw [y]
    exact (site_eq j.adj j.vs j.ns W.holes seed).symm
  have bothOK : AllIn (RushRearSafe.Buf (PairVec (atTicket j x) x.2.m))
      (both (atTicket j x) x.2.m x.2.g x.1).1 := by rw [e]; exact adj
  exact weaken (pairs j u hd md (pass legal).1 (Nat.le_of_not_gt budget) need idx bothOK)
    (fun _ => ScanLog.paid)
#print axioms pairs
#print axioms scan_at
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
