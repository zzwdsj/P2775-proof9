import FinalBillSchedule
import FinalIntAdjust
import FinalIntGuards
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged
variable {T : RootedTree} {W : World}

def batches (j : Job T W) :=
  if 80≤T.vertices.length then timeline j 9 {} .small else timeline j 1 {} .last

theorem batches_ok (j : Job T W) :
    Sized T.vertices.length (j.cpp.bills.length*(T.vertices.length+1)) (batches j) := by
  rw [batches,Job.cpp]
  split <;> rw [Job.cpp_play] <;> exact timeline_ok _ _ _ _
#print axioms batches_ok

-- where fill and destruction; LB zero fill, temporary rows, updates and destruction.
def tableWork (n D K H : Nat) (on : Bool) :=
  2*(2*(K+1)*(K+H+1)) +
    if on then 4*((D+1)*(n+1))+4*(n+1)+2*(D*n) else 0

theorem setup_tables (j : Job T W) (on : Bool) :
    let n := T.vertices.length
    let rs := rows T W.robot W.holes
    let K := (rs.map targets).sum
    let H := (rs.map holes).sum
    tableWork n rs.length K H on≤setupEvents n ∧
      fits32 ((K:Int)+H+1) ∧ fits32 (2*((K:Int)+1)) ∧
      fits32 (↑(2*(K+1)*(K+H+1):Nat)) ∧ fits32 ((rs.length:Int)+2) := by
  intro n rs K H
  have tk : K<n := (capacity_totals j.vs j.va).1
  have hh : H<n := (capacity_totals j.vs j.va).2.1
  have d : rs.length<n := Nat.lt_of_le_of_lt (suffix_size rs) tk
  have hi : n<1000 := j.hi
  have w := Nat.mul_le_mul (show 2*(K+1)≤2*n by omega) (show K+H+1≤2*n by omega)
  rw [Nat.mul_mul_mul_comm] at w
  have a := Nat.mul_le_mul_right (n+1) (show rs.length+1≤n+1 by omega)
  have b := Nat.mul_le_mul_right n (Nat.le_of_lt d)
  have := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
  unfold tableWork setupEvents fits32
  rw [Nat.mul_assoc 2 n n]
  split <;> omega
#print axioms setup_tables

theorem execution_cost (j : Job T W) :
    let n := T.vertices.length
    let bs := batches j
    let v := travel (0,0) bs
    Within n v.1 ∧
    setupEvents n+j.cpp.bills.length*rearEvents j+v.2+(total j).1≤30027000*(n*n)*n ∧
    (∀ l r, bs=l++r → Within n (travel (0,0) l).1) ∧
    3*peakCells n≤1500*(n*n) ∧ (total j).2 := by
  intro n bs v
  have p : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) (capacity_totals j.vs j.va).1
  have a := batches_ok j
  obtain ⟨cap,cost,pre⟩ := reuse_all p (c:=(0,0)) ⟨Nat.zero_le _,Nat.zero_le _⟩ bs a.2
  have lim := Nat.le_trans cost (Nat.mul_le_mul_right _ a.1)
  obtain ⟨good,top,space⟩ := final_cost j
  refine ⟨cap,?_,pre,space,good⟩
  apply Nat.le_trans _ top
  unfold allEvents
  dsimp only
  rw [Nat.mul_add,← Nat.mul_assoc j.cpp.bills.length]
  dsimp only [v,bs,n] at lim ⊢
  omega
#print axioms execution_cost
end P2775Temporal.Scan.Phys
