import CostFinalForward
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

def stages (j : Job T W) : Nat → Trials → Phase → List StageData
  | 0,_,_ => []
  | k+1,p,s =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let r := (j.roundExec p B blank.loc).result
    (p,B)::(if bestCost r.2<infCost ∨ r.1=infCost then [] else
      stages j k (updateTrials p B r.1) (nextPhase n r.1))

def stageBatches (j : Job T W) (a : StageData) := passBatches j a.1 a.2
def stageCost (j : Job T W) (a : StageData) := (roundUnits j a.1 a.2).1

theorem stage_eq (j : Job T W) (fuel : Nat) (p : Trials) (s : Phase) :
    let l := stages j fuel p s
    l.length=(j.play fuel p s blank.loc).bills.length ∧
    l.flatMap (stageBatches j)=timeline j fuel p s ∧
    (l.map (stageCost j)).sum=(attempts j fuel p s).1 := by
  induction fuel generalizing p s with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let r := (j.roundExec p B blank.loc).result
    obtain ⟨a,b,c⟩ := ih (updateTrials p B r.1) (nextPhase n r.1)
    dsimp only [stages,Job.play,timeline,attempts]
    rw [(j.round_exec p B).2.1]
    split
    · simp [stageBatches,stageCost]
    simp only [List.length_cons,List.flatMap_cons,List.map_cons,List.sum_cons]
    exact ⟨congrArg Nat.succ a,congrArg (List.append _) b,congrArg (Nat.add _) c⟩
#print axioms stage_eq

def roundsUsed (j : Job T W) :=
  if 80≤T.vertices.length then stages j 9 {} .small else stages j 1 {} .last

theorem rounds_eq (j : Job T W) :
    (roundsUsed j).length=j.cpp.bills.length ∧
    (roundsUsed j).flatMap (stageBatches j)=batches j ∧
    ((roundsUsed j).map (stageCost j)).sum=(total j).1 := by
  unfold roundsUsed Job.cpp batches total
  split <;> rw [Job.cpp_play] <;> exact stage_eq _ _ _ _
#print axioms rounds_eq

def trims (j : Job T W) := (roundsUsed j).flatMap fun a => 0::(passForward j a).2
def frontBlocks (j : Job T W) := ((roundsUsed j).map fun a => (passForward j a).1).sum

theorem forward_total (j : Job T W) :
    (trims j).length=(batches j).length ∧ frontBlocks j≤8*(total j).1 := by
  obtain ⟨_,a,b⟩ := rounds_eq j
  rw [← a,← b]
  refine ⟨?_,sum_scaled _ _ _ _ fun x _ => (forward_pass j x).1⟩
  unfold trims
  generalize roundsUsed j=l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih]
    exact congrArg (· + _) (forward_pass j x).2
#print axioms forward_total
end P2775Temporal.Scan.Phys
