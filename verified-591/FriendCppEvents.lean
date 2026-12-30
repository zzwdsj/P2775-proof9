import FriendCppBounds
import CachedCalls
namespace P2775Temporal.Scan.Phys
variable {n B : Nat} {L : Calls} {cs rs : List Layer}
def missSteps (on : Bool) (n : Nat) (cs : List Layer) : Cache → List Request → Nat
  | _,[] => 0
  | c,x::xs =>
    (if on && (c (slot n cs x)).isSome then 0 else cs.length-1) +
      missSteps on n cs (fetch on n cs c x).2 xs

theorem miss_bound (on : Bool) (n : Nat) (cs : List Layer) (c : Cache) (l : List Request) :
    missSteps on n cs c l ≤ l.length*cs.length := by
  induction l generalizing c with
  | nil => simp [missSteps]
  | cons x xs ih =>
    rw [missSteps,List.length_cons,Nat.succ_mul]
    have := ih (fetch on n cs c x).2
    split <;> omega
#print axioms miss_bound

theorem request_count (cs : List Layer) (L : Calls) : (requests cs L).length≤2*L.length := by
  rw [Nat.mul_comm]
  apply friend_flat
  intro x _
  rw [List.length_map]
  split <;> decide
#print axioms request_count

-- A candidate pays for the final test even if the price guard fails.
def stationUnits (n : Nat) (L : Calls) (B : Nat) (r : Layer) (rs : List Layer) :=
  let C := r.side.length
  sortCharge C + 3*(C+1) + L.length*(288*(C+2)) +
    (stationCalls L B r rs).length*saveCharge + advanceCharge (n*n)

theorem station_units (r : Layer) (bit : r.canStop≤1) (cap : L.length≤36*(n*n)) :
    stationUnits n L B r rs ≤ stationCharge (n*n) r.side.length := by
  have a := friend_station_calls L B r rs bit
  have b := Nat.mul_le_mul cap (show 36*(r.side.length+1)≤288*(r.side.length+2) by omega)
  have c := Nat.mul_le_mul_right (288*(r.side.length+2)) cap
  unfold stationUnits stationCharge saveCharge
  dsimp only
  rw [show 3*2*3*4*4=288 by decide,← Nat.mul_assoc (36*(n*n)) (288*(r.side.length+2))]
  omega
#print axioms station_units

def chainUnits (n : Nat) (L : Calls) (B : Nat) (cs rs : List Layer) :=
  let r := cs.length
  let on := decide (8≤r ∧ 64≤L.length)
  let req := requests cs L
  3*(r+1) + (if on then 2*(3*(r+1)*(2*n+1)) else 0) +
    req.length*4 + missSteps on n cs cold req +
    req.length*(r+2)*2 + (cachedCalls n L B cs rs).length*saveCharge +
    advanceCharge (n*n) + 3*36*(n*n)

theorem chain_units (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) (flow : FlowBound n L)
    (cap : L.length≤36*(n*n)) :
    chainUnits n L B cs rs ≤ chainCharge n cs.length := by
  let on := decide (8≤cs.length ∧ 64≤L.length)
  have a := miss_bound on n cs cold (requests cs L)
  have b := request_count cs L
  have c := Nat.mul_le_mul_right cs.length b
  have d := Nat.mul_le_mul_right cs.length cap
  have e := friend_chain_calls L B cs rs
  unfold chainUnits chainCharge saveCharge
  rw [cached_calls flow plain ne]
  unfold on at a
  have f := Nat.mul_le_mul_right (cs.length+2) b
  have g := Nat.mul_le_mul_right (cs.length+2) cap
  rw [← Nat.mul_assoc, Nat.mul_right_comm L.length 2] at e
  rw [Nat.mul_add L.length cs.length 1,Nat.mul_one] at e
  rw [Nat.mul_assoc 2] at c f
  rw [Nat.mul_assoc 3 36, Nat.mul_comm (36*(n*n)) 3, Nat.mul_assoc 3 (36*(n*n))]
  rw [Nat.mul_add (36*(n*n)),Nat.mul_add (36*(n*n)) 4,Nat.mul_assoc (36*(n*n)) (cs.length+2) (2+(4*(9+1)+6)) |>.symm]
  dsimp only
  rw [Nat.mul_add (36*(n*n)) cs.length 2] at g ⊢
  split <;> omega
#print axioms chain_units
end P2775Temporal.Scan.Phys
