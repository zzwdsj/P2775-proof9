import FinalRushExprDispatch
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

def headOps (j : Job T W) (a : ForwardTables) (M : Nat) : Log :=
  [.read "line" 1 (T.par W.robot),.read "tasks" 1 (a.count targets 1),
    .calc "H M init" [(initial j).length,M,6*M,6*M*M],.vector "init" (.make (6*M*M))]

def beginOK (I : InputTree) (j : Job I.tree W) (a : ForwardTables) (M : Nat) :=
  Index 1 (line I W).length ∧ (line I W)[1]?=some (I.tree.par W.robot) ∧
  Index (I.tree.par W.robot) I.n ∧ Index 0 (a.D+1) ∧ Index 1 (a.D+2) ∧
  Machine (a.count targets 1) ∧ Machine (initial j).length ∧ Machine ((initial j).length+2:Int) ∧
  M=min ((initial j).length+2) (a.count targets 1)+1 ∧
  Machine M ∧ Machine (6*(M:Int)) ∧ Machine (6*(M:Int)*M) ∧ Machine ((M:Int)+1)

def Decoding (M : Nat) :=
  ∀ t k l : Nat, t<6 → k<M → l<M →
    let x := decode t k l
    Address M M t k 0 (l:Int) ∧ initId M x=(t*M+k)*M+l ∧
    Index (initId M x) (6*M*M) ∧ x.need.toNat=t%2 ∧
    Machine (-((t/2:Nat):Int)) ∧ Machine ((k:Int)+1) ∧ Machine ((l:Int)+1)

theorem decode_ok (j : Job T W) (width : M=initWidth T W.robot W.holes)
    (hi : 6*M*M≤5988006) : Decoding M := by
  obtain ⟨_,_,inc,cells⟩ := Phys.init_slots j
  rw [← width] at inc cells
  intro t k l ht hk hl x
  obtain ⟨addr,lt⟩ := cells t k l ht hk hl
  have bit : x.need.toNat=t%2 := by
    unfold x decode
    by_cases ht : t%2=1
    · simp [ht]
    · simp [show t%2=0 by omega]
  have tag : 2*(-x.b).toNat+x.need.toNat=t := by
    rw [bit]; change 2*(-(-((t/2:Nat):Int))).toNat+t%2=t; omega
  have eq : initId M x=(t*M+k)*M+l := by rw [initId,tag]; rfl
  unfold fits32 at inc
  exact ⟨addr,eq,by unfold Index; omega,bit,by unfold Machine; omega,
    by unfold Machine; omega,by unfold Machine; omega⟩

def EntriesOK (I : InputTree) (j : Job I.tree W) (a : ForwardTables) (d : StageData) :=
  let M := entryWidth j a
  let c := entryCode j a M d.2
  let log := (issue M c startInit).1
  let v := stateAt M c
  let tail := TraceFinal.sweep M v (initStates M) 0
  let P := RearLog I j a M d.2
  Pass j a d ∧ beginOK I j a M ∧
  c=(sections j a M d.2).flatMap (eraseSection j a M d.2) ∧
  (entries j.adj W.robot W.holes a d.2)=
    (headOps j a M++log++tail.1++[.vector "p" .drop,.vector "base" .drop,.vector "init" .drop],tail.2) ∧
  Checked P M (a.count holes 1) a.D d.2 c ∧
  Replay P M (a.count holes 1) a.D startInit c log v ∧ Writes M c ∧
  Decoding M ∧ (∀ i, v i≤infCost) ∧ AllIn (SweepOp M) tail.1

theorem entries_ok (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t)
    {d : StageData} (md : d∈roundsUsed (b.job f ne)) (h : Pass (b.job f ne) (tab I W) d) :
    EntriesOK I (b.job f ne) (tab I W) d := by
  unfold EntriesOK
  intro M c log v tail P
  let j := b.job f ne
  let a := tab I W
  have u : Located a I.tree.vertices.length 1 (rows I.tree W.robot W.holes) :=
    I.located b.start (I.path_spec b.start) W.holes
  have width : M=initWidth I.tree W.robot W.holes := h.1
  have ck := entry_code b f ne md h
  obtain ⟨k,_,_,_,hi,sz,_⟩ := job_safe j u
  rw [← width] at hi sz
  refine ⟨h,?_,(from_sections j u M d.2).symm,rfl,ck,replay ck,writes ck,
    decode_ok j width sz,after_issue M c hi⟩
  have hd : a.D<I.n := I.route_size b.start
  have n := b.small
  have len : I.tree.vertices.length=I.n := List.length_range
  have step := I.step b.start ne
  have one : 1≤a.D := by
    change 1≤(I.route W.robot).length
    rw [step.2.2,List.length_cons]; omega
  have hbase : (initial j).length≤999 := (direct_safe j).1
  obtain ⟨six,prod,inc,_⟩ := Phys.init_slots j
  rw [← width] at six prod inc
  change beginOK I j a M
  exact ⟨(on_line b one).1,by rw [line,step.2.2]; rfl,(graph_access I n _ step.2.1 false).1,
    by unfold Index; omega,by unfold Index; omega,by unfold Machine; omega,by unfold Machine; omega,
    by unfold Machine; omega,by simp [M,j,a,entryWidth,initial],by unfold Machine; omega,six,prod,inc⟩

-- Embed a chosen write in entries without a search by value or a uniqueness assumption.
theorem entry_write (j : Job I.tree W) (d : StageData) (h : EntriesOK I j a d)
    (p q : Code) (x : Item)
    (cut : entryCode j a (entryWidth j a) d.2=p++.store x::q) :
    let M := entryWidth j a
    let i := initId M x.1
    let old := stateAt M p i
    Index i (6*M*M) ∧ Machine old ∧ Machine (min old x.2 : Nat) ∧
    ∃ tail, (entries j.adj W.robot W.holes a d.2).1=
      headOps j a M++(issue M p startInit).1++
        [.read "init" i old,.write "init" i (min old x.2)]++tail := by
  intro M i old
  obtain ⟨_,_,_,eq,_,_,wr,_⟩ := h
  obtain ⟨ix,_,_,_,mo,_,mn,log,_⟩ := wr p q x cut
  refine ⟨ix,mo,mn,?_⟩
  rw [eq]
  dsimp only
  rw [log]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩
#print axioms decode_ok
#print axioms entries_ok
#print axioms entry_write
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
