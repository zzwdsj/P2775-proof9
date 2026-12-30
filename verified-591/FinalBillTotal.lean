import FinalBillRear
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged
variable {T : RootedTree} {W : World}
-- Element visits including table setup + teardown and bounds for two passes of DFS.
def setupEvents (n : Nat) := 40*n + 8*(n*n) + 4*((n+1)*(n+1)) + 2*n*n
-- Row clear/growth, state relocation and destruction, terminal scan and trim.
def lifeEvents (n : Nat) :=
  4*(4*(n*n))*22 + 6*(36*(n*n))*5 + 2*(18*(n*n)) + 6*(n*n)
def allEvents (j : Job T W) :=
  let n := T.vertices.length
  setupEvents n + j.cpp.bills.length * (rearEvents j + (n+1)*lifeEvents n) + (total j).1

theorem life_bound (n : Nat) (p : 0<n) :
    (n+1)*lifeEvents n≤3000*(n*n)*n := by
  have e : lifeEvents n=1474*(n*n) := by unfold lifeEvents; omega
  rw [e,Nat.mul_comm,Nat.mul_add,Nat.mul_one]
  have a := Nat.mul_le_mul_left (n*n) p
  rw [Nat.mul_one] at a
  rw [Nat.mul_assoc,Nat.mul_assoc 3000]
  omega
#print axioms life_bound

theorem final_cost (j : Job T W) :
    let n := T.vertices.length
    (total j).2 ∧ allEvents j≤30027000*(n*n)*n ∧ 3*peakCells n≤1500*(n*n) := by
  intro n
  obtain ⟨cert,runs,_,bound,space⟩ := physical_bounds j
  have pos : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) (capacity_totals j.vs j.va).1
  have s : setupEvents n ≤ 3*preprocessing n := by unfold setupEvents preprocessing; omega
  have life := Nat.mul_le_mul runs (life_bound n pos)
  have rear := Nat.mul_le_mul_left j.cpp.bills.length (rear_events j)
  rw [Nat.mul_left_comm _ 3] at rear
  unfold allEvents
  dsimp only
  rw [Nat.mul_add]
  unfold n at *
  rw [Nat.mul_assoc 10000000] at bound
  rw [Nat.mul_assoc 3000] at life
  rw [Nat.mul_assoc 30027000]
  exact ⟨cert,by omega,by omega⟩
#print axioms final_cost

theorem same_output {K H n : Nat} {L : Calls} (ok : Certified n K H L) :
    let s := L.foldl (storeAdd K H) blank
    ∃ b c, Writes none K H L s b ∧ Writes (some (0,0)) K H L s c ∧
      (∀ i, Defined (c i).v) ∧ emit b 0 s.keys=emit c 0 s.keys ∧
      emit c 0 s.keys=some (switchRow L) ∧ clearLoc K H s.loc s.keys=blank.loc := by
  obtain ⟨b,old,_,e,_⟩ := ok.2.2.2 none
  obtain ⟨c,new,all,h,clear⟩ := candidate ok
  exact ⟨b,c,old,new,all,e.trans h.symm,h,clear⟩
#print axioms same_output
end P2775Temporal.Scan.Phys
