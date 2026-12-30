import RushRearSafeGrid
namespace P2775Temporal.Scan.FinalIntegration.RushRearSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {B : Nat} {d : StageData}

theorem allocated (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (md : d∈roundsUsed j) (finite : d.2<infCost) : 80≤a.n := by
  rw [u.size]
  apply Classical.byContradiction
  intro h
  rw [roundsUsed,if_neg h,Phys.stages] at md
  rcases List.mem_cons.mp md with rfl|m
  · exact Nat.lt_irrefl _ finite
  · split at m
    · contradiction
    · rw [Phys.stages] at m; contradiction

def PairChecked (j : Job T W) (a : ForwardTables) (B : Nat) (x : Ticket) (r z : Pay) :=
  let v := actualBins j x
  let q := observedGrid j x r z
  let m := initWidth T W.robot W.holes
  let dist := x.2.h-1
  Index (indexPay r) 5 ∧ Index (indexPay z) 5 ∧
  Machine ((indexPay r:Int)+1) ∧ Machine ((indexPay z:Int)+1) ∧
  v.G.length≤999 ∧ v.S.length≤999 ∧ v.Y.length≤999 ∧
  (payCounts r z).cg≤2 ∧ (payCounts r z).cs≤2 ∧ (payCounts r z).cy≤2 ∧ payFront r z≤2 ∧
  ((firstGuard j x r z).2=true → (fitsTest v r z).2=true →
    (uTable dist)[indexPay r]?=some (payU dist r) ∧
    (sTable dist)[indexPay z]?=some (payS dist z) ∧
    PaySafe v dist x.2.base r z ∧
    Covers (Buf (PriceVec v)) (price v dist x.2.base r z).1 ∧
    Machine ((q.price:Int)+q.c) ∧
    Covers (Buf (fun _ _ => False)) (prefixOps "A" q.ready) ∧
    Covers (Buf (fun _ _ => False)) (prefixOps "L" q.locked) ∧
    ∀ k∈q.as, Covers (Guard a q) (outer q m B k).1 ∧
      ∀ l∈q.ls, Machine ((k:Int)+l) ∧ Covers (Guard a q) (inner q a m B k l).1 ∧
        Covers (OfferStep m (a.count holes 1) a.D) (offer m (a.count holes 1) B (q.item k l)))

theorem pair_checked (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (hd : a.D<1000) (md : d∈roundsUsed j) {x : Ticket} (mx : x∈tickets j) (r z : Pay) :
    PairChecked j a d.2 x r z := by
  unfold PairChecked
  intro v q m dist
  have hi := j.hi
  have n2 : 2≤T.vertices.length := distinct_length (l:=[W.robot,T.root])
    (by simp [j.ns]) (by simp [show W.robot∈T.vertices from j.vs,T.root_mem])
  have cap := capacity_totals j.vs j.va
  have width : m≤T.vertices.length := by unfold m initWidth; omega
  have H : a.count holes 1≤999 := by rw [u.counts]; omega
  have cp : q.c≤2 := (counters r z).2.2.2.2.2.1
  have idx (p : Pay) : Index (indexPay p) 5 ∧ Machine ((indexPay p:Int)+1) := by
    cases p <;> simp [indexPay,Index,Machine]
  obtain ⟨_,_,distOK,_,_,g,s,y,_⟩ := actual_pay j u mx
  have eq : v=nativeBins j x := (grid_eq j mx r z).1
  have dep : DepthVec v.G 999 ∧ DepthVec v.S 999 ∧ DepthVec v.Y 999 := by
    rw [eq]; exact ⟨g,s,y⟩
  obtain ⟨_,_,cg,cs,cy,cf,_⟩ := counters r z
  refine ⟨(idx r).1,(idx z).1,(idx r).2,(idx z).2,dep.1.1,dep.2.1.1,dep.2.2.1,cg,cs,cy,cf,?_⟩
  intro ok fit
  obtain ⟨_,_,ur,sz,_,pay,grid⟩ := (pair_projection j u mx (stage_bound j md) r z).2.2 ok fit
  have budget : q.price+q.c≤3011000 := grid.2.2.1
  refine ⟨ur,sz,pay,price_ops dep.1 dep.2.1 dep.2.2 distOK pay,by unfold Machine; omega,
    prefix_ops _ grid.1,prefix_ops _ grid.2.1,?_⟩
  intro k mk
  have safe := tests (B:=d.2) grid u width (by change q.c≤_; omega) (allocated j u md) mk
  refine ⟨safe.1,?_⟩
  intro l ml
  have kl : k+l≤7998 := (grid.2.2.2 k mk).2.2.2 l ml |>.1
  have ka := (grid.1.2 k mk).2.1
  have ll := (grid.2.1.2 l ml).2.1
  exact ⟨(safe.2 l ml).1,(safe.2 l ml).2,offer_ops (by omega) (by omega) H
    (by change k≤_; omega) (by change l≤_; omega)
    (by change -2≤-(q.c:Int) ∧ -(q.c:Int)≤0; omega)
    ((grid.2.2.2 k mk).2.2.2 l ml).2.2.1 _⟩

theorem attempt_ops (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {f : Fork} {m : Nat} (h : (f,m)∈attemptsM j a) (B : Nat) :
    let x := candidate f m
    let g := (f.remain m).toNat
    Machine ((m:Int)+1) ∧ Machine ((f.b.sizeY:Int)+1) ∧ Machine (f.remain m) ∧
    ((mTest f m).2=true → Machine (f.d+1 : Int) ∧ Machine ((f.d:Int)+1+f.probe.toNat) ∧
      Machine (2*((f.d:Int)+1+f.probe.toNat)) ∧ Machine f.walk ∧
      Machine (-((m:Int)-f.b.y0)) ∧ Machine x.1 ∧
      (x.1>B → ∀ k : Ticket → Code, mCode f B k m=mCode f B (fun _ => []) m) ∧
      Covers (Buf (PairVec f.b m)) (both f.b m g x.1).1) := by
  intro x g
  obtain ⟨_,_,mg,inc,_,_,pass⟩ := test_safe j u h B (fun _ => [])
  obtain ⟨z,mz,mv⟩ := List.mem_flatMap.mp h
  have sub := (first_only (j.adj.seenKey W.holes) [] (actualSeeds j a)).1 mz
  rw [raw_eq j u] at sub
  have seed := actual_seed j (List.mem_filter.mp sub).1
  obtain ⟨k,mk,e⟩ := List.mem_map.mp mv
  have bound : f.b.sizeY≤999 ∧ f.b.sizeG≤999 ∧ f.b.y0≤999 ∧ f.d≤999 ∧ f.chain≤998001 := by
    have eq := (Prod.mk.inj e).1
    rw [← eq]
    cases z with
    | child | probe => exact ⟨seed.1,seed.2.1,seed.2.2.1,Nat.zero_le _,Nat.zero_le _⟩
    | deep => exact ⟨seed.1.1,seed.1.2.1,seed.1.2.2.1,seed.2.1,seed.2.2.1⟩
  have mem : m∈List.range' 1 f.b.sizeY := by rw [← (Prod.mk.inj e).1,← (Prod.mk.inj e).2]; exact mk
  have ml := List.mem_range'_1.mp mem
  refine ⟨inc,by unfold Machine; omega,mg,?_⟩
  intro ok
  obtain ⟨_,cost,y,p,_⟩ := pass ok
  have gg : g≤999 := by
    have le : g≤f.b.sizeG := (m_ranges f mem ok).2.2.1
    omega
  have bit : f.probe.toNat≤1 := by cases f.probe <;> decide
  change x.1≤1001002 at cost
  refine ⟨?_,?_,?_,?_,?_,?_,?_,both_ops _ _ _ _ y p bound.1 bound.2.1 (by omega) gg⟩
  · unfold Machine; omega
  · unfold Machine; omega
  · unfold Machine; omega
  · unfold Machine Fork.walk; omega
  · unfold Machine; omega
  · unfold Machine; omega
  · intro over knt
    change f.walk+((m:Int)-f.b.y0).natAbs>B at over
    simp only [mCode,ok,if_true,over]

#print axioms allocated
#print axioms pair_checked
#print axioms attempt_ops
end P2775Temporal.Scan.FinalIntegration.RushRearSafe
