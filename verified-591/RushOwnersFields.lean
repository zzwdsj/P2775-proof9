import RushOwnersProgram
namespace P2775Temporal.Scan.FinalIntegration.RushOwners
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def fixed : Statement → List (Name × Nat)
  | (.install x k,_) => [(x,k)]
  | _ => []

def whereSize (a : ForwardTables) :=
  2*(a.count targets 1+1)*(a.count targets 1+a.count holes 1+1)

def releaseLB (a : ForwardTables) : Statement → List Act
  | (.destroy .holeLB,_) => if 80≤a.n then [.drop .holeLB (bulk ((a.D+1)*(a.n+1)))] else []
  | (.destroy .taskLB,_) => if 80≤a.n then [.drop .taskLB (bulk ((a.D+1)*(a.n+1)))] else []
  | _ => []

def FieldProof (j : Job T W) (a : ForwardTables) :=
  let xs := setupBody j a
  let tab := xs.flatMap tables ++ endSolver.flatMap (releaseLB a)
  xs.flatMap fixed=[(.side,a.D+1),(.tasks,a.D+2),(.holes,a.D+2),(.loc,whereSize a)] ∧
  (∀ p∈xs.flatMap fixed, Scope p.2 [] [.make p.1 p.2,.drop p.1 (bulk p.2)] []) ∧
  tab=(if 80≤a.n then tableActs a.n a.D else []) ∧
  Scope (2*((a.D+1)*(a.n+1))+(a.n+1)) [] tab [] ∧
  Scope (entryLimit (entryWidth j a) (baseSize j)) []
    (entryOpen (entryWidth j a) (baseSize j) ++ entryClose (entryWidth j a) (baseSize j)) []

theorem field_proof (j : Job T W) (a : ForwardTables) : FieldProof j a := by
  unfold FieldProof
  intro xs tab
  have z (l : List Nat) : (l.map fun i =>
      (Tag.bucket i (sideTrace j a i),(sideTrace j a i).flatMap (markOp W.holes))).flatMap fixed=[] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have t : tab=(if 80≤a.n then tableActs a.n a.D else []) := by
    unfold tab xs
    rw [assign_order]
    by_cases e : 80≤a.n <;> simp [endSolver,fields,destroy,releaseLB,e,tableActs,List.append_assoc]
  have k := entry_scope (entryWidth j a) (baseSize j) (by simp [baseSize])
  refine ⟨?_,fun _ _ => bulk_scope ..,t,?_,k.1.join k.2⟩
  · unfold xs setupBody
    dsimp only
    split <;> simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,z,fixed,
      List.nil_append,List.append_nil] <;> rfl
  · rw [t]
    split
    · exact (table_scope ..).1
    · exact .nil (Nat.zero_le _)
#print axioms field_proof

-- Sum the owner budgets using actual setup dimensions, including both
-- outer arrays, the assign temporary, and simultaneous old/new line buffers.
def quota (j : Job T W) (a : ForwardTables) :=
  graphSlots j+2*a.n+4*a.n+2*(a.D+2)+
    ((List.range (a.D+1)).map (sideStore j)).sum+
    whereSize a+2*((a.D+1)*(a.n+1))+2*(a.D+1)+(a.n+1)+
    entryLimit (entryWidth j a) (baseSize j)+seenCells j+10*(a.n+1)+64

theorem quota_eq (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    quota j a=resident j := by
  have len := (j.adj.base_perm j.vs j.ns j.ha).length_eq
  rw [List.length_append,List.length_map] at len
  change (j.adj.sideDepths W.holes W.robot).length+1=(rearPoints T W.robot W.holes).length at len
  have w : entryWidth j a=initWidth T W.robot W.holes := by
    rw [entryWidth,u.counts,len]; rfl
  have d : a.D=T.dep W.robot := by
    have g := u.stop
    simp only [rows,List.length_map,List.length_range'] at g
    omega
  have e : (rows T W.robot W.holes).length=T.dep W.robot := by simp [rows]
  simp only [quota,resident,whereSize,entryLimit,fixedTables,w,d,u.size,u.counts,e,
    Nat.mul_assoc 6,Nat.mul_assoc 2]
  omega
#print axioms quota_eq

end P2775Temporal.Scan.FinalIntegration.RushOwners
