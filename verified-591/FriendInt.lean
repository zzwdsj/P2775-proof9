import LoopSizes
namespace P2775Temporal.Scan
def fits32 (x : Int) := -2147483648 ≤ x ∧ x ≤ 2147483647

theorem friend_adjust {free busy m : Int}
    (lo : 0 ≤ m) (hi : m ≤ free + busy) :
    (0 ≤ free-m → free-m ≤ free) ∧ (free-m < 0 → -(free-m) ≤ busy) := by
  omega
#print axioms friend_adjust

theorem friend_station {m ds C T K b0 avail : Int}
    (d : 0 ≤ ds) (lo : max 0 (-avail-b0) ≤ m)
    (hi : m ≤ min (C-ds) (T-K-b0)) :
    0 ≤ m+ds ∧ m+ds ≤ C ∧ -avail ≤ b0+m ∧ K+(b0+m) ≤ T := by
  omega
#print axioms friend_station

-- Before adding the bias, the intermediate signed index may be negative.
theorem friend_index {tag width k stride bias b count : Int}
    (t : 0 ≤ tag) (w : 0 < width) (s : 0 < stride)
    (key : 0 ≤ k) (off : 0 ≤ b+bias) (endoff : b+bias < stride)
    (h : 0 ≤ bias) (hs : bias < stride) (limit : tag*width+k < count)
    (cap : count*stride ≤ 18000000) :
    let base := (tag*width+k)*stride
    fits32 (tag*width) ∧ fits32 (tag*width+k) ∧ fits32 base ∧
    fits32 (base+b) ∧ 0 ≤ base+b+bias ∧ base+b+bias < count*stride := by
  intro base
  have a := Int.mul_nonneg t (Int.le_of_lt w)
  have c := Int.mul_le_mul_of_nonneg_right (show tag*width+k+1 ≤ count by omega)
    (Int.le_of_lt s)
  rw [Int.add_mul,Int.one_mul] at c
  have e := Int.mul_le_mul_of_nonneg_left (show 1 ≤ stride by omega)
    (show 0 ≤ tag*width+k by omega)
  rw [Int.mul_one] at e
  unfold fits32
  dsimp [base]
  omega
#print axioms friend_index

-- Worst prefix after j updates, including cache misses with no backing array.
def friendScan : List Int → Int → Int → Int × Int
  | [],q,w => (q,w)
  | x::xs,q,w => friendScan xs (q+x) (w+↑(q+x).natAbs)

theorem friend_walk (xs : List Int) (q w : Int)
    (steps : ∀ x ∈ xs, -1 ≤ x ∧ x ≤ 1)
    (range : ↑q.natAbs + (xs.length : Int) ≤ 1998)
    (acc : 0 ≤ w ∧ w + 1998 * (xs.length : Int) ≤ 1996002) :
    let out := friendScan xs q w
    out.1.natAbs ≤ 1998 ∧ 0 ≤ out.2 ∧ out.2 ≤ 1996002 := by
  induction xs generalizing q w with
  | nil => simp [friendScan] at *; omega
  | cons x xs ih =>
    simp only [List.length_cons] at range acc
    have := steps x (.head _)
    exact ih _ _ (fun y m => steps y (.tail _ m)) (by omega) (by omega)
#print axioms friend_walk

theorem friend_mul {x y : Int} (a : 0 ≤ x) (b : x ≤ 999)
    (c : -1 ≤ y) (d : y ≤ 1000) : -999 ≤ x*y ∧ x*y ≤ 999000 := by
  have := Int.mul_le_mul_of_nonneg_left c a
  have := Int.mul_le_mul_of_nonneg_left d a
  omega
#print axioms friend_mul

theorem friend_adaptive {v lower k absB last best delta n : Int}
    (a : 0 ≤ v ∧ v ≤ 50000000) (b : 0 ≤ lower ∧ lower ≤ 2000000)
    (c : 0 ≤ k ∧ k ≤ 999) (d : 0 ≤ absB ∧ absB ≤ 999)
    (e : 0 ≤ last ∧ last ≤ 1000000000) (f : 0 ≤ best ∧ best ≤ 1000000000)
    (g : 0 ≤ delta ∧ delta ≤ 2997) (h : 0 ≤ n ∧ n ≤ 999) :
    fits32 (v+lower-k) ∧ fits32 (v+lower-k-absB) ∧
    fits32 (last+n/2) ∧ fits32 (best+delta) ∧ fits32 (24*n+1) ∧
    fits32 (1000000000+4) ∧ v+lower < 1000000000 := by
  unfold fits32
  omega
#print axioms friend_adaptive
end P2775Temporal.Scan
