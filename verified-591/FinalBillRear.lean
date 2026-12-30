import FinalBillCounts
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged
variable {T : RootedTree} {W : World}
def kidsN (j : Job T W) :=
  let G := j.adj
  let xs := G.kids W.robot
  2*xs.length+(xs.flatMap fun a => (G.rearScan a).2).length

theorem kids_count (j : Job T W) :
    (j.adj.kept W.holes W.robot).length≤(j.adj.seeds W.robot).length ∧
    (j.adj.seeds W.robot).length≤kidsN j := by
  refine ⟨((first_sub _ _ _).trans List.filter_sublist).length_le,?_⟩
  let G := j.adj
  have aux (xs : List Nat) :
      (xs.flatMap fun a => G.follow (T.vertices.length+1-T.dep a) [] a).length =
      (xs.flatMap fun a => (G.rearScan a).2).length := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨_,e⟩ := G.locate_follow (T.vertices.length+1-T.dep a) a []
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,e,List.length_map,ih]
      rfl
  unfold kidsN Adj.seeds Adj.deepSeeds
  dsimp only
  rw [List.length_append,aux]
  unfold G at *
  split
  · split <;> simp only [List.length_append,List.length_map,List.length_nil] <;> omega
  · simp
#print axioms kids_count

-- Per-element allowance for a pair of lexicographically compared vectors.
def signature (n : Nat) := 4*n+2*(n+1)*(2*n+3)
def gridWork (n : Nat) :=
  12+4*(4*n+4)+2*sortCharge (4*n+3)+(n+1)*(n+2)
def rearEvents (j : Job T W) :=
  let n := T.vertices.length
  let raw := (j.adj.seeds W.robot).length
  let kept := (j.adj.kept W.holes W.robot).length
  let roots := 2+(j.adj.kids W.robot).length
  2*(6*(n*n))+10*(n+1)+sortCharge n+
    roots*(12*n+2*sortCharge n)+
    raw*(8*n+2*sortCharge n+signature n)+
    kept*(8*n+2*sortCharge n+1)+mTests j+
    (tickets j).length*(14*(n+1)+2*sortCharge n+36*gridWork n)

theorem rear_events (j : Job T W) : rearEvents j ≤ 3*j.adj.rearBill W.robot := by
  let n := T.vertices.length
  have a := kids_count j
  have r := Nat.mul_le_mul_right (8*n+2*sortCharge n+signature n) a.2
  have k := Nat.mul_le_mul_right (8*n+2*sortCharge n+1) (Nat.le_trans a.1 a.2)
  have t := Nat.mul_le_mul_right (perM n) (ticket_pairs j)
  have m : mTests j≤pairs j := kept_pairs j
  have gp : gridWork n=payment n := by unfold gridWork payment; omega
  have y : 8*n+2*sortCharge n+signature n+(8*n+2*sortCharge n+1)≤3*childSetup n := by
    unfold signature childSetup
    rw [Nat.mul_assoc 2 (n+1)]
    have := Nat.mul_le_mul (show 1≤n+1 by omega) (show 1≤2*n+3 by omega)
    omega
  have z := Nat.mul_le_mul_left (kidsN j) y
  rw [Nat.mul_add,Nat.mul_left_comm _ 3] at z
  have q := Nat.mul_le_mul_left (pairs j) (show 1≤perM n by unfold perM; omega)
  rw [Nat.mul_one] at q
  unfold rearEvents
  change 2*(6*(n*n))+10*(n+1)+sortCharge n+
    (2+(j.adj.kids W.robot).length)*(12*n+2*sortCharge n)+_+_+mTests j+
    (tickets j).length*(14*(n+1)+2*sortCharge n+36*gridWork n) ≤
    3*rearCharge n (2+(j.adj.kids W.robot).length) (kidsN j) (pairs j)
  rw [gp,show 14*(n+1)+2*sortCharge n+36*payment n=perM n from rfl]
  unfold rearCharge forkSetup
  rw [show 4*n+(8*n+2*sortCharge n)=12*n+2*sortCharge n by omega]
  unfold tickets n at *
  omega
#print axioms rear_events
end P2775Temporal.Scan.Phys
