import RearVisits
import SafeStart
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

def frontCharges (n : Nat) (rs : List Layer) (bills : List Nat) :=
  ∀ c∈bills, Charges n rs c

theorem front_total {n : Nat} {rs : List Layer} {bills : List Nat}
    (g : frontCharges n rs bills) (room : mass rs<n) :
    bills.sum≤bills.length*(1000000*(n*n)*n) := by
  induction bills with
  | nil => simp
  | cons c l ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ m => g _ (.tail _ m)))
      (Nat.le_trans ((g c (.head _)).bound room) (Nat.mul_le_mul_left _ (Nat.le_of_lt room)))
#print axioms front_total

theorem tree_cost {A : Holes} {bills : List Nat}
    (g : ChildList T s xs) (fork : Nat → Nat) (kids : Nat → List Nat)
    (good : ∀ a∈xs, ChildList T (fork a) (kids a))
    (inside : ∀ a∈xs, ∀ y∈kids a, branchVertices T (fork a) y ⊆ branchVertices T s a)
    (va : ValidHoles T.cutTree A)
    (work : frontCharges T.vertices.length (rows T s A) bills)
    (attempts : bills.length=1 ∨ (80≤T.vertices.length ∧ T.vertices.length<1000 ∧
      Rounds T.vertices.length .small 0 0 bills.length)) :
    let n := T.vertices.length
    let pairs := 2*visitsAt T s xs+(xs.map (fun a => visitsAt T (fork a) (kids a))).sum
    let rear := rearCharge n (2+xs.length) (2*xs.length+(xs.flatMap kids).length) pairs
    preprocessing n+bills.length*rear+bills.sum≤10000000*(n*n)*n ∧ peakCells n≤500*(n*n) := by
  intro n pairs rear
  obtain ⟨hr,hy,hm⟩ := all_forks g fork kids good inside
  have room : mass (rows T s A)<n := (capacity_totals g.valid va).2.2
  have f := front_total work room
  have pos : 0<n := by omega
  have r : rear≤30000*(n*n)*n := rear_cost pos hr (Nat.le_trans hy hm) hm
  have lim : bills.length≤9 := by
    rcases attempts with e|⟨lo,hi,q⟩
    · omega
    exact nine_rounds q lo hi
  have q := Nat.mul_le_mul lim r
  have b := Nat.le_trans f (Nat.mul_le_mul_right _ lim)
  have := (overhead pos).1
  have : n*n≤n*n*n := by simpa using Nat.mul_le_mul_left (n*n) pos
  rw [Nat.mul_assoc 30000] at q
  change bills.sum≤9*(1000000*(n*n)*n) at b
  rw [Nat.mul_assoc 1000000] at b
  rw [Nat.mul_assoc 10000000]
  exact ⟨by omega,(overhead pos).2⟩
#print axioms tree_cost
end Scan
end P2775Temporal
