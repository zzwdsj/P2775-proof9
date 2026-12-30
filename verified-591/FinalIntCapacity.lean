import FinalBillGrid
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged
variable {T : RootedTree} {W : World} {n K H : Nat} {L : Calls}

theorem init_slots (j : Job T W) :
    let M := initWidth T W.robot W.holes
    fits32 (6*(M:Int)) ∧ fits32 (6*(M:Int)*M) ∧ fits32 ((M:Int)+1) ∧
    ∀ t a l : Nat, t<6 → a<M → l<M →
      Address M M t a 0 (l:Int) ∧ (t*M+a)*M+l<6*M*M := by
  intro M
  have w : 0<M ∧ M≤999 := by
    have := (capacity_totals j.vs j.va).1
    have := j.hi
    unfold M initWidth; omega
  have := Nat.mul_le_mul (show 6*M≤5994 by omega) w.2
  simp only [fits32,← Int.natCast_mul]
  refine ⟨by omega,by have h : (6:Int)*M*M=↑(6*M*M:Nat) := by simp
                      rw [h]; omega,by omega,?_⟩
  intro t a l ht ha hl
  have u := Nat.mul_le_mul_right M (show t+1≤6 by omega)
  rw [Nat.succ_mul] at u
  have v := Nat.mul_le_mul_right M (show t*M+a+1≤6*M by omega)
  rw [Nat.succ_mul] at v
  exact ⟨address_ok (by omega) (by omega) (by omega) ha (by omega) (by omega),by omega⟩
#print axioms init_slots

def liveCost (oldCap oldSize rows count : Nat) :=
  let cur := (Vec.mk 0 (max oldCap rows) 0).batch count
  let buf := (Vec.mk 0 0 0).batch rows
  oldSize+rows*22+buf.moved*22+count*5+cur.moved*5+rows+count

theorem live_bound (cert : Certified n K H L) (hi : n<1000) {cap old : Nat}
    (c : cap≤2*(36*(n*n))) (o : old≤36*(n*n)) :
    let rows := (L.foldl (storeAdd K H) blank).keys.length
    let count := (switchRow L).length
    let cur := (Vec.mk 0 (max cap rows) 0).batch count
    cur.cap≤2*(36*(n*n)) ∧ fits32 (cur.cap:Int) ∧ fits32 (rows:Int) ∧
    fits32 (count:Int) ∧ liveCost cap old rows count≤lifeEvents n := by
  intro rows count cur
  have a : rows≤4*(n*n) := cert.2.1
  have b : count≤36*(n*n) := cert.2.2.1
  have x := clear_reserve cap rows count _ c (by omega) b
  have y := grow ⟨0,0,0⟩ rows (by decide)
  have := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
  simp only [liveCost,lifeEvents,fits32,cur] at *
  omega
#print axioms live_bound

theorem detailed_bound (j : Job T W) (B : Nat) :
    let n := T.vertices.length
    let out := (tickets j).flatMap (j.adj.process W.robot W.holes B)
    paymentsCost j B≤rearEvents j ∧ out.length≤75*(n*n)*n ∧
    (total j).2 ∧ allEvents j≤30027000*(n*n)*n ∧ 3*peakCells n≤1500*(n*n) := by
  intro n out
  refine ⟨?_,?_,final_cost j⟩
  · apply Nat.le_trans (payments_cap j B)
    unfold rearEvents
    dsimp only
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
  · have h := offers_count j B
    dsimp only at h
    rw [← List.flatMap_assoc] at h
    apply Nat.le_trans h
    unfold n
    rw [Nat.mul_mul_mul_comm, Nat.mul_comm T.vertices.length (T.vertices.length*T.vertices.length),← Nat.mul_assoc]
    exact Nat.le_refl _
#print axioms detailed_bound
end P2775Temporal.Scan.Phys
