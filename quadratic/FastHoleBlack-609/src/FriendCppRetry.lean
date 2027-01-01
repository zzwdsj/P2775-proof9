import FriendCppRound
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged
variable {T : RootedTree} {W : World} {rs : List Layer}

theorem billed (q : LoopPlan rs) (n K H : Nat) (p : Trials) (L : Calls) (B : Nat)
    (loc : Locations) : ∃ d, friendBill n q d=(q.exec n K H p L B loc).bill := by
  induction q generalizing L B loc with
  | last =>
    cases L with
    | nil => exact ⟨0,rfl⟩
    | cons => exact ⟨1,rfl⟩
  | @station r tail g bit t ih =>
    cases L with
    | nil => exact ⟨0,rfl⟩
    | cons x xs =>
      let out := drain K H loc (stationCalls (x::xs) B r tail)
      obtain ⟨d,e⟩ := ih out.1 B out.2
      exact ⟨d+1,congrArg (stationCharge (n*n) r.side.length + ·) e⟩
  | @chain cs tail ne pl edge t ih =>
    cases L with
    | nil => exact ⟨0,rfl⟩
    | cons x xs =>
      let out := drain K H loc (cachedCalls n (x::xs) B cs tail)
      let C := cppPolicy n p cs tail out.1 B
      simp only [LoopPlan.exec,List.isEmpty_cons,Bool.false_eq_true,if_false,Execution.charge]
      split
      · obtain ⟨d,e⟩ := ih (reduceCalls out.1 tail C) C out.2
        exact ⟨d+1,congrArg (chainCharge n cs.length + ·) e⟩
      · obtain ⟨d,e⟩ := ih out.1 B out.2
        exact ⟨d+1,congrArg (chainCharge n cs.length + ·) e⟩
#print axioms billed

def roundUnits (j : Job T W) (p : Trials) (B : Nat) :=
  let rs := rows T W.robot W.holes
  audit T.vertices.length (rs.map targets).sum (rs.map holes).sum p
    (treePlan j.va j.vs j.ns) (j.adj.countedEntries W.robot W.holes B) B

def attempts (j : Job T W) : Nat → Trials → Phase → Nat × Prop
  | 0,_,_ => (0,True)
  | fuel+1,p,s =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let r := (j.roundExec p B blank.loc).result
    let a := roundUnits j p B
    if bestCost r.2<infCost ∨ r.1=infCost then a else
      let b := attempts j fuel (updateTrials p B r.1) (nextPhase n r.1)
      (a.1+b.1,a.2 ∧ b.2)

def Accounted (j : Job T W) (a : Nat × Prop) (bills : List Nat) :=
  a.2 ∧ a.1≤bills.sum ∧ ∃ ds : List Nat, ds.map (friendBill T.vertices.length (treePlan j.va j.vs j.ns))=bills

theorem retry_ok (j : Job T W) (fuel : Nat) (p : Trials) (s : Phase) :
    Accounted j (attempts j fuel p s) (j.play fuel p s blank.loc).bills := by
  induction fuel generalizing s p with
  | zero => exact ⟨trivial,Nat.le_refl _,[],rfl⟩
  | succ k ih =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let rs := rows T W.robot W.holes
    let e := j.roundExec p B blank.loc
    obtain ⟨good,cost⟩ := job_round j p B
    obtain ⟨d,eq⟩ := billed (treePlan j.va j.vs j.ns) n (rs.map targets).sum
      (rs.map holes).sum p (j.adj.start W.robot W.holes B) B blank.loc
    rw [attempts,Job.play]
    dsimp only
    rw [(j.round_exec p B).2.1]
    split
    · exact ⟨good,by rw [List.sum_cons,List.sum_nil,Nat.add_zero]; exact cost,[d],by rw [List.map_cons,eq]; rfl⟩
    · obtain ⟨ok,le,ds,h⟩ := ih (updateTrials p B e.result.1) (nextPhase n e.result.1)
      exact ⟨⟨good,ok⟩,Nat.add_le_add cost le,d::ds,by rw [List.map_cons,h,eq]; rfl⟩
#print axioms retry_ok

def total (j : Job T W) :=
  if 80≤T.vertices.length then attempts j 9 {} .small else attempts j 1 {} .last

theorem total_ok (j : Job T W) : Accounted j (total j) j.cpp.bills := by
  rw [total,Job.cpp]
  split <;> rw [Job.cpp_play] <;> exact retry_ok _ _ _ _
#print axioms total_ok

theorem physical_bounds (j : Job T W) :
    let n := T.vertices.length
    (total j).2 ∧ j.cpp.bills.length≤9 ∧ j.cpp.loc=blank.loc ∧
    preprocessing n+j.cpp.bills.length*j.adj.rearBill W.robot+(total j).1≤10000000*(n*n)*n ∧
    peakCells n≤500*(n*n) := by
  intro n
  obtain ⟨ok,le,ds,eq⟩ := total_ok j
  obtain ⟨pair,_,lim,clear,_,cost,_⟩ := j.cpp_bounds
  have len : ds.length=j.solve.1 := by rw [← pair]; dsimp only; rw [← eq,List.length_map]
  exact ⟨ok,lim,clear,Nat.le_trans (Nat.add_le_add_left le _) cost,(j.friend_cost ds len).2⟩
#print axioms physical_bounds
end P2775Temporal.Scan.Phys
