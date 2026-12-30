import FriendInt
import EntryBreaks
namespace P2775Temporal.Scan
-- 3 depth lists, d chain nodes and at most 3 individual releases.
theorem friend_prefix (l : List Nat) (k : Nat) (len : l.length ≤ 3999)
    (depth : ∀ x∈l, x≤1999) : (l.take k).sum ≤ 7994001 := by
  exact Nat.le_trans (side_sum l depth) (Nat.le_trans
    (Nat.mul_le_mul_right _ len) (by decide))
#print axioms friend_prefix

theorem friend_pay (d : Nat) (r z : Pay) (hd : d≤999) :
    -2 ≤ payU d r + payS d z ∧ payU d r + payS d z ≤ 2000 := by
  cases r <;> cases z <;> simp [payU,payS] <;> omega
#print axioms friend_pay

theorem friend_entry {dist probe chain diff yy gg debit pay A L a l c lb : Int}
    (h : 0≤dist ∧ dist≤999) (p : 0≤probe ∧ probe≤1)
    (q : 0≤chain ∧ chain≤998001) (f : 0≤diff ∧ diff≤999)
    (y : 0≤yy ∧ yy≤998001) (g : 0≤gg ∧ gg≤998001)
    (d : 0≤debit ∧ debit≤4004) (u : -2≤pay ∧ pay≤2000)
    (ra : 0≤A ∧ A≤7994001) (rl : 0≤L ∧ L≤7994001)
    (i : 0≤a ∧ a≤999) (j : 0≤l ∧ l≤999) (k : 0≤c ∧ c≤2)
    (b : 0≤lb ∧ lb≤2000000) :
    let cost := 2*(dist+1+probe)+chain+diff+yy+gg
    let price := cost+debit+pay
    0≤price ∧ cost+debit<3100000 ∧ price+A+a+c<1000000000 ∧
    price+A+L+a+l+c<1000000000 ∧ price+A+L+lb<1000000000 := by
  dsimp only
  omega
#print axioms friend_entry

theorem friend_corridor {v donation locked za zz w yy lb k absB : Int}
    (price : 0≤v ∧ v≤50000000) (fee : 0≤donation ∧ donation≤999)
    (lock : 0≤locked ∧ locked≤999000) (prod : 0≤za ∧ za≤999000)
    (tri : 0≤zz ∧ zz≤999000) (walk : 0≤w ∧ w≤1996002)
    (release : 0≤yy ∧ yy≤999000) (lower : 0≤lb ∧ lb≤2000000)
    (key : 0≤k ∧ k≤999) (flow : 0≤absB ∧ absB≤999) :
    let pre := v+donation+locked+za
    let cost := pre-zz/2+w
    let val := cost+yy/2
    fits32 pre ∧ fits32 (pre-zz/2) ∧ fits32 cost ∧ fits32 val ∧
    fits32 (val+lb) ∧ fits32 (val+k+absB) ∧ val+lb<1000000000 ∧
    val+k+absB<1000000000 := by
  dsimp only
  unfold fits32
  omega
#print axioms friend_corridor

theorem friend_fee {v donation p extra dis k absB lb : Int}
    (price : 0≤v ∧ v≤50000000) (fee : 0≤donation ∧ donation≤999)
    (pref : 0≤p ∧ p≤998001) (adjust : 0≤dis ∧ dis≤extra ∧ extra≤4)
    (key : 0≤k ∧ k≤999) (flow : 0≤absB ∧ absB≤999)
    (lower : 0≤lb ∧ lb≤2000000) :
    let base := v+donation+p+extra
    0≤base-dis ∧ base<1000000000 ∧ base-dis+lb<1000000000 ∧
    base-dis+k+absB<1000000000 ∧ v+p+donation+999<1000000000 := by
  dsimp only
  omega
#print axioms friend_fee
end P2775Temporal.Scan
