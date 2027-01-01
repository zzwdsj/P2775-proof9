import SegmentSafety
import RearCost
namespace P2775Temporal
namespace Scan
variable {n c k : Nat} {rs : List Layer}

inductive Charges (n : Nat) : List Layer → Nat → Prop where
  | halt {rs} : Charges n rs 0
  | single {r rs c} : Charges n rs c →
      Charges n (r::rs) (stationCharge (n*n) r.side.length+c)
  | chain {cs rs c} : cs≠[] → Charges n rs c →
      Charges n (cs++rs) (chainCharge n cs.length+c)

theorem Charges.bound (g : Charges n rs c) (room : mass rs<n) :
    c≤1000000*(n*n)*mass rs := by
  induction g with
  | halt => exact Nat.zero_le _
  | @single r rs c _ ih =>
    rw [show mass (r::rs)=1+r.side.length+mass rs by simp [mass,units],Nat.mul_add] at *
    exact Nat.add_le_add (station_cost (by omega) (by omega)) (ih (by omega))
  | @chain cs rs c ne _ ih =>
    have e : mass (cs++rs)=mass cs+mass rs := by
      suffices ∀ l, mass (l++rs)=mass l+mass rs from this cs
      intro l
      induction l with
      | nil => simp [mass]
      | cons r l ih => simp only [mass,List.cons_append,List.map_cons,List.sum_cons] at *; omega
    have := length_mass cs
    have pos : 0<cs.length := List.length_pos_iff.mpr ne
    rw [e] at room ⊢
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_trans (chain_cost (by omega) pos)
      (Nat.mul_le_mul_left _ this)) (ih (by omega))
#print axioms Charges.bound

def preprocessing (n : Nat) :=
  20*n + 4*(n*n) + 2*((n+1)*(n+1)) + 2*n*n
def peakCells (n : Nat) :=
  32*n + 2*((n+1)*(n+1)) + 4*(n*n) + 6*(n*n) + 18*(n*n) +
  4*(n*n)*(4+2*9) + 36*(n*n)*5 + n*(2*n+4) + 40*(n+1)

theorem overhead (p : 0<n) :
    preprocessing n≤40*(n*n) ∧ peakCells n≤500*(n*n) := by
  have := sq_pos p
  have := (cells p p p (Nat.le_refl _) (Nat.le_refl _)).2.2.2
  have := Nat.mul_le_mul_left n (show 2*n+4≤6*n by omega)
  rw [Nat.mul_left_comm n 6] at this
  unfold preprocessing peakCells
  rw [Nat.mul_assoc 2 n n]
  omega
#print axioms overhead

theorem total_cost {roots ys pairs : Nat} (room : mass rs<n) (g : Charges n rs c)
    (hr : roots≤3*n) (hy : ys≤3*n) (hm : pairs≤3*n)
    (attempts : k=1 ∨ (80≤n ∧ n<1000 ∧ Rounds n .small 0 0 k)) :
    preprocessing n+k*(rearCharge n roots ys pairs+c)≤10000000*(n*n)*n ∧
    peakCells n≤500*(n*n) := by
  have lim : k≤9 := by
    rcases attempts with e|⟨lo,hi,q⟩
    · omega
    exact nine_rounds q lo hi
  have pos : 0<n := by omega
  obtain ⟨pre,space⟩ := overhead pos
  have f := Nat.le_trans (g.bound room) (Nat.mul_le_mul_left _ (Nat.le_of_lt room))
  have r := rear_cost pos hr hy hm
  have q := Nat.mul_le_mul lim (Nat.add_le_add r f)
  have : n*n≤n*n*n := by simpa using Nat.mul_le_mul_left (n*n) pos
  rw [Nat.mul_assoc 30000,Nat.mul_assoc 1000000] at q
  rw [Nat.mul_assoc 10000000]
  omega
#print axioms total_cost
end Scan
end P2775Temporal
