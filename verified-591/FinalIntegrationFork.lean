import FinalIntegrationPayment
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def actualSeeds (j : Job T W) (a : ForwardTables) :=
  TraceFinal.seeds (TraceFinal.stages j.adj W.robot W.holes a)
def kept (j : Job T W) (a : ForwardTables) :=
  firstOnly (j.adj.seenKey W.holes) [] (actualSeeds j a)

def candidate (f : Fork) (m : Nat) : Ticket :=
  let g := (f.remain m).toNat
  let cost := f.walk+((m:Int)-f.b.y0).natAbs
  (cost,⟨f.need,f.y,f.d+1,m,g,cost+(f.b.adjust m g).1⟩)

def tested (j : Job T W) (z : Seed) :=
  let f := forkFor j.adj W.robot W.holes z
  (List.range' 1 f.b.sizeY).map fun m => (f,m)

def attemptsM (j : Job T W) (a : ForwardTables) := (kept j a).flatMap (tested j)
def issued (t : Fork × Nat) : List Ticket :=
  if (mTest t.1 t.2).2 then [candidate t.1 t.2] else []

theorem raw_eq (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    actualSeeds j a=(j.adj.seeds W.robot).filter (probeGuard T W.robot W.holes) := by
  have eq : canProbe T W.robot W.holes a=probeGuard T W.robot W.holes := by
    funext z
    cases z <;> simp [canProbe,probeGuard,u.counts]
  rw [actualSeeds,stages_val,eq,j.adj.cpp_deep j.vs j.ns]
  rfl
#print axioms raw_eq

theorem issued_eq (j : Job T W) (z : Seed) :
    (tested j z).flatMap issued=j.adj.countedTickets W.robot W.holes z := by
  rw [← counted,tested,List.flatMap_map,Vectors.mScan]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply,issued,candidate,m_test,Fork.remain]
#print axioms issued_eq

theorem visits_eq (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    (attemptsM j a).length=mTests j ∧ (attemptsM j a).flatMap issued=tickets j ∧
    ∀ B, ((attemptsM j a).flatMap fun t => (issued t).filter fun x => decide (x.1≤B))=
      (tickets j).filter fun x => decide (x.1≤B) := by
  have e : kept j a=j.adj.kept W.holes W.robot := stage_kept j u
  have h : (attemptsM j a).flatMap issued=tickets j := by
    rw [attemptsM,e,List.flatMap_assoc]
    simp only [issued_eq,tickets]
  refine ⟨?_,h,?_⟩
  · rw [attemptsM,e,← m_exact,List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z m
    have mem := (List.mem_filter.mp ((first_only (j.adj.seenKey W.holes) []
      ((j.adj.seeds W.robot).filter (probeGuard T W.robot W.holes))).1 m)).1
    simp only [Function.comp_apply,tested,List.length_map,List.length_range',(m_input j mem).1]
  · intro B
    rw [← h]
    generalize attemptsM j a=l
    induction l <;> simp_all only [List.flatMap_nil,List.flatMap_cons,List.filter_append,List.filter_nil]
#print axioms visits_eq

theorem test_safe (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {f : Fork} {m : Nat} (h : (f,m)∈attemptsM j a) (B : Nat) (k : Ticket → Code) :
    let g := f.remain m
    let x := candidate f m
    Machine ((f.b.y0:Int)+f.b.gf.length) ∧ Machine ((f.b.y0:Int)+f.b.gf.length-f.blocked) ∧
    Machine g ∧ Machine ((m:Int)+1) ∧ Machine ((m:Int)-f.b.y0) ∧
    ((mTest f m).2=false → mCode f B k m=notes (.test "m<=size+1" true::(mTest f m).1)) ∧
    ((mTest f m).2=true → x∈tickets j ∧ x.1≤1001002 ∧
      MoveOK f.b.yf f.b.yo (m-1) x.1 ∧
      MoveOK f.b.gf f.b.go g.toNat (x.1+(cppAdjust f.b.yf f.b.yo (m-1)).1) ∧
      (both f.b m g.toNat x.1).2.1=x.2.base ∧
      (both f.b m g.toNat x.1).2.2.2.length=m ∧ (both f.b m g.toNat x.1).2.2.1.length=g.toNat) := by
  have mem := h
  obtain ⟨z,mz,hz⟩ := List.mem_flatMap.mp h
  have sub := (first_only (j.adj.seenKey W.holes) [] (actualSeeds j a)).1 mz
  rw [raw_eq j u] at sub
  have raw := (List.mem_filter.mp sub).1
  obtain ⟨v,mv,eq⟩ := List.mem_map.mp hz
  cases eq
  let F := forkFor j.adj W.robot W.holes z
  have info : ForkSafe F.b F.blocked ∧ F.d≤999 ∧ F.chain≤998001 ∧ F.blocked≤999 := by
    have s := actual_seed j raw
    unfold F
    cases z with
    | child | probe => exact ⟨s,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    | deep l r y =>
      have le := (chain_limits W.holes (l++[r])).2.1
      exact ⟨s.1,s.2.1,s.2.2.1,Nat.le_trans le s.2.1⟩
  obtain ⟨⟨sy,sg,y,all⟩,d,c,bl⟩ := info
  have mlim : m≤999 := by
    have q : m∈List.range' 1 F.b.sizeY := mv
    have := List.mem_range'_1.mp q
    omega
  have gf : F.b.gf.length≤999 := by unfold Vectors.sizeG at sg; omega
  obtain ⟨mg,md,_,adj⟩ := all m mv
  intro g x
  change Machine ((F.b.y0:Int)+F.b.gf.length) ∧ Machine ((F.b.y0:Int)+F.b.gf.length-F.blocked) ∧ _
  refine ⟨by unfold Machine; omega,by unfold Machine; omega,mg,by unfold Machine; omega,md,?_,?_⟩
  · intro no
    simp only [mCode,no,Bool.false_eq_true,if_false,List.append_nil]
  intro ok
  have cost : x.1≤1001002 := (pre_price F.probe d c mlim y).2.2.2.1
  have pass := (m_test F m).mp ok
  obtain ⟨a1,a2,_,l1,l2⟩ := adj pass.1 pass.2.1 x.1 cost
  refine ⟨?_,cost,a1,a2,?_,?_,?_⟩
  · rw [← (visits_eq j u).2.1]
    exact List.mem_flatMap.mpr ⟨_,mem,by simp only [issued,ok,if_true]; exact .head _⟩
  · rw [both_val]; rfl
  · rw [both_val]; exact l1
  · rw [both_val]; exact l2
#print axioms test_safe
end P2775Temporal.Scan.FinalIntegration
