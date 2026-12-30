import FinalBillForest
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged
variable {T : RootedTree} {W : World}

def keyTotal (j : Job T W) (path : Seed → List Vectors) :=
  ((j.adj.seeds W.robot).map fun x => keyEvents (seedVectors j x) (path x)).sum

def KeptPath (j : Job T W) (path : Seed → List Vectors) :=
  ∀ x∈j.adj.seeds W.robot,
    (path x).length≤2*((j.adj.kids ((invocation x).center W.robot)).length+1)

-- Fill, exhaustive six-tag readback, teardown, key inspection and all grids.
theorem entry_ledger (j : Job T W) (B : Nat) (path : Seed → List Vectors)
    (contract : KeptPath j path) :
    let M := initWidth T W.robot W.holes
    3*(6*(M*M))+keyTotal j path+paymentsCost j B≤2*rearEvents j := by
  intro M
  have w : M≤T.vertices.length := by
    have := (capacity_totals j.vs j.va).1
    unfold M initWidth; omega
  have sq := Nat.mul_le_mul w w
  have k := keys_total j path contract
  have g := payments_cap j B
  unfold keyTotal rearEvents
  dsimp only
  rw [Nat.mul_add (j.adj.seeds W.robot).length,Nat.mul_add (tickets j).length]
  omega
#print axioms entry_ledger

-- Charge terminal scan and clear even if the current batch is trimmed or
-- never reaches the last station. There is at most one last station per pass.
def extraScans (bs : List Batch) := (bs.map fun b => 2*b.2+1).sum

theorem scans_bound (c : Caps) (bs : List Batch) :
    extraScans bs≤(travel c bs).2 := by
  induction bs generalizing c with
  | nil => simp [extraScans,travel]
  | cons b bs ih =>
    have a := ih (retained c b)
    simp only [extraScans,List.map_cons,List.sum_cons,travel,work] at *
    omega
#print axioms scans_bound

theorem simultaneous (j : Job T W) (l r : List Batch) (b : Batch)
    (eq : batches j=l++b::r) (i k : Nat) (a : i≤b.1) (d : k≤b.2) :
    let n := T.vertices.length
    let c := (travel (0,0) l).1
    let R := ((Vec.mk 0 c.1 0).batch i).cap
    let U := ((Vec.mk 0 (max c.2 b.1) 0).batch k).cap
    fits32 (R:Int) ∧ fits32 (U:Int) ∧
    peakCells n+22*(c.1+R)+5*c.2≤2000*(n*n) ∧
    peakCells n+22*R+5*(c.2+U)≤2000*(n*n) ∧
    peakCells n+22*(2*R)+5*U≤2000*(n*n) ∧
    peakCells n+22*R+5*(2*U)≤2000*(n*n) := by
  intro n c R U
  have h : Within n c := (execution_cost j).2.2.1 l (b::r) eq
  have g := (batches_ok j).2 b (by rw [eq]; simp)
  have tr := transient h g i k a d
  have sp : peakCells n≤500*(n*n) := (physical_bounds j).2.2.2.2
  have hi : n<1000 := j.hi
  have sq := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
  dsimp only at tr
  unfold R U fits32
  omega
#print axioms simultaneous

-- The additive envelope includes the original rear allowance as well as
-- the measured grid, key and initialization terms, so overlaps are harmless.
theorem combined_cost (j : Job T W) (on : Bool)
    (passes : List (Nat × (Seed → List Vectors)))
    (len : passes.length=j.cpp.bills.length)
    (ok : ∀ p∈passes, KeptPath j p.2) :
    let n := T.vertices.length
    let rs := rows T W.robot W.holes
    let M := initWidth T W.robot W.holes
    let bs := batches j
    let entries := (passes.map fun p =>
      3*(6*(M*M))+keyTotal j p.2+paymentsCost j p.1).sum
    let setup := 2*forestWork j+tableWork n rs.length (rs.map targets).sum (rs.map holes).sum on
    setup+entries+j.cpp.bills.length*rearEvents j+(travel (0,0) bs).2+
      extraScans bs+(total j).1≤90081000*(n*n)*n := by
  intro n rs M bs entries setup
  have a : entries≤passes.length*(2*rearEvents j) :=
    map_cap _ _ _ (fun p m => entry_ledger j p.1 p.2 (ok p m))
  rw [len,Nat.mul_left_comm] at a
  have s : setup≤2*setupEvents n := by
    unfold setup
    rw [Nat.two_mul (setupEvents n)]
    exact Nat.add_le_add (forest_bound j).2 (setup_tables j on).1
  have e := scans_bound (0,0) bs
  have h := (execution_cost j).2.1
  unfold bs at e ⊢
  unfold n at s ⊢
  rw [Nat.mul_assoc 90081000]
  rw [Nat.mul_assoc 30027000] at h
  omega
#print axioms combined_cost
end P2775Temporal.Scan.Phys
