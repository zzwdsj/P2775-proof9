import RushFrontSafeMoves
namespace P2775Temporal.Scan.FinalIntegration.RushFrontSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {n K H i j B C : Nat} {rs cs : List Layer} {raw L : Calls}

def capAt (a : ForwardTables) (h : Bool) :=
  roomAt a.D a.layer (if h then holes else targets) h
def tab (a : ForwardTables) (h : Bool) := fillLB a.n a.D (capAt a h)
def cellOps (a : ForwardTables) (i q : Nat) : Log :=
  let t := q-capAt a false i
  let h := q-capAt a true i
  [.lower [(.task (i+1) t,tab a false (i+1) t)],.calc "taskLB.write" [i,q,tab a false i q],
   .lower [(.hole (i+1) h,tab a true (i+1) h)],.calc "holeLB.write" [i,q,tab a true i q]]

def WritesLB (a : ForwardTables) :=
  ∀ i, i<a.D →
    Index i (a.D+1) ∧ Index (i+1:Nat) (a.D+1) ∧ Index (i+2:Nat) (a.D+2) ∧
    (∀ h : Bool, let v := if h then holes else targets
                 let x := a.count v (i+1)
                 let y := a.count v (i+2)
                 y≤x ∧ Machine ((x:Int)-y) ∧ Machine (capAt a h i) ∧
                 (capAt a h i:Int)=(x:Int)-y+if h ∧ i=0 then 1 else 0) ∧
    (∃ head : Log, head.length=5 ∧
      tableOps a i=head++(List.range' 1 a.n).flatMap (cellOps a i)++[Op.test "q<=n" false]) ∧
    ∀ q∈List.range' 1 a.n, Index q (a.n+1) ∧ Machine ((q:Int)+1) ∧
      ∀ h : Bool, let k := capAt a h i
                  let w := tab a h (i+1) (q-k)
                  Machine ((q:Int)-k) ∧ Index (max 0 ((q:Int)-k)) (a.n+1) ∧
                  max 0 ((q:Int)-k)=↑(q-k:Nat) ∧ Machine ((q:Int)+w) ∧
                  tab a h i q=q+w ∧ tab a h i q≤998001

theorem writes_lb (hi : a.n<1000) (path : a.D<a.n) (ok : TableSafe a) : WritesLB a := by
  intro i lt
  refine ⟨by unfold Index; omega,by unfold Index; omega,by unfold Index; omega,?_,?_,?_⟩
  · intro h v x y
    have eq : x=y+v (a.layer (i+1)) := suffix_write a v lt
    have le : x≤999000 := by
      have p := ok.1 (i+1) lt
      unfold x v; split <;> omega
    have e : capAt a h i=x-y+(if h ∧ i=0 then 1 else 0) := rfl
    rw [e]; unfold Machine; split <;> omega
  · unfold tableOps
    exact ⟨_,rfl,rfl⟩
  · intro q m
    have qle : q≤a.n := by have := List.mem_range'.mp m; omega
    refine ⟨by unfold Index; omega,by unfold Machine; omega,?_⟩
    intro h k w
    obtain ⟨diff,idx,eq,bound⟩ := ok.2 i lt q qle h
    have ew : tab a h i q=q+w := eq
    have cap : tab a h i q≤998001 := bound
    exact ⟨diff,idx,by omega,by unfold Machine; omega,ew,cap⟩
#print axioms writes_lb

def LBSetup (I : InputTree) (W : World) :=
  let a := I.tables (line I W) W.holes
  WritesLB a ∧
  ∃ pre : Log, setup I (line I W) W.holes=pre++
    if 80≤a.n then
      [Op.calc "taskLB.assign" [a.D+1,a.n+1],.calc "holeLB.assign" [a.D+1,a.n+1]]++
        (List.range a.D).reverse.flatMap (tableOps a)
    else []

theorem setup_lb (b : Board I W) : LBSetup I W := by
  refine ⟨writes_lb (a:=I.tables (line I W) W.holes) b.small (I.route_size b.start) (tables_safe b),?_⟩
  unfold setup
  exact ⟨_,rfl⟩
#print axioms setup_lb

end P2775Temporal.Scan.FinalIntegration.RushFrontSafe
