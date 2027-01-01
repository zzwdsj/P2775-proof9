import AFMachineSource
namespace AFMachineNumeric
open AFMachineAudit

theorem mul_abs_bound (a b:Int) (A B:Nat) (ha:a.natAbs≤A) (hb:b.natAbs≤B):
    (a*b).natAbs≤A*B := by rw [Int.natAbs_mul];exact Nat.mul_le_mul ha hb

-- AF.cpp:13, tri's *actual* pre-division int multiplication is safe.
theorem triangle (x:Int) (hx:0≤x ∧ x≤1002) :
  I32 (x+1) ∧ I32 (x*(x+1)) ∧ 0≤x*(x+1)/2 ∧ x*(x+1)/2≤502503 := by
  have h:=bounded_mul hx (show 0≤x+1 ∧ x+1≤1003 by omega)
  unfold I32;omega

-- AF.cpp:535-538. All multiplications/additions are int, not long long.
theorem station_temp (a l b c z y x m h0 pr:Int)
    (ha:0≤a ∧ a≤1000) (hl:0≤l ∧ l≤1000) (hk:a+l≤1000)
    (hb:0≤b ∧ b≤1000) (hc:0≤c ∧ c≤48000000)
    (hz:0≤z ∧ z≤1) (hy:0≤y ∧ y≤2) (hx:0≤x ∧ x≤a ∧ x≤2)
    (hm:0≤m ∧ m≤1000) (hh:0≤h0 ∧ h0≤1) (hp:0≤pr ∧ pr≤1000000) :
    let L:=(1-z)*l+y
    let fee:=c+3*z+(if y=2 then 1 else 0)
    let B:=b+(1+z)-x-h0-m
    let A:=a-x+z*l+max 0 (-B)
    let debt:=max B 0
    let reward:=2*(if z=1 ∧ m>0 ∧ x<2 then 1 else 0)
    I32 ((1-z)*l) ∧ I32 (z*l) ∧ I32 L ∧ I32 fee ∧
    I32 B ∧ I32 A ∧ I32 debt ∧ I32 (fee+pr) ∧
    I32 (fee+pr-reward+A+L+debt) := by
  have p:=bounded_mul (show 0≤1-z ∧ 1-z≤1 by omega) hl
  have q:=bounded_mul hz hl
  dsimp only
  by_cases defY:y=2
  · simp only [defY,if_true]
    by_cases reward:z=1 ∧ m>0 ∧ x<2
    · simp only [reward,if_true]; unfold I32; rw [Int.max_def,Int.max_def]; split <;> split <;> omega
    · simp only [reward,if_false]; unfold I32; rw [Int.max_def,Int.max_def]; split <;> split <;> omega
  · simp only [defY,if_false]
    by_cases reward:z=1 ∧ m>0 ∧ x<2
    · simp only [reward,if_true]; unfold I32; rw [Int.max_def,Int.max_def]; split <;> split <;> omega
    · simp only [reward,if_false]; unfold I32; rw [Int.max_def,Int.max_def]; split <;> split <;> omega

-- AF.cpp:417-418. Clamped m in Heights::area; prefix arrays
-- sum at most r^2. Bound every signed multiplication and partial sum.
theorem chain_area_temp (l r m x sm sl sr:Int)
    (lr:1≤l ∧ l≤r ∧ r≤1000) (mm:l-1≤m ∧ m≤r)
    (hx:-1000≤x ∧ x≤1000)
    (ss:0≤sm ∧ sm≤1000000 ∧ 0≤sl ∧ sl≤1000000 ∧ 0≤sr ∧ sr≤1000000) :
    I32 ((m-l+1)*x) ∧ I32 ((r-m)*x) ∧
    I32 ((m-l+1)*x-sm) ∧ I32 ((m-l+1)*x-sm+sl) ∧
    I32 ((m-l+1)*x-sm+sl+sr) ∧ I32 ((m-l+1)*x-sm+sl+sr-sm) ∧
    -6000000≤(m-l+1)*x-sm+sl+sr-sm-(r-m)*x ∧
    (m-l+1)*x-sm+sl+sr-sm-(r-m)*x≤6000000 := by
  have a:=mul_abs_bound (m-l+1) x 1000 1000 (by omega) (by omega)
  have b:=mul_abs_bound (r-m) x 1000 1000 (by omega) (by omega)
  unfold I32;omega

-- AF.cpp:571-578. The two areas are conservatively bounded by 6M.
theorem chain_fee_temp (a l b c r d wh bl:Int)
    (ha:0≤a ∧ a≤1000) (hl:0≤l ∧ l≤1000) (hb:0≤b ∧ b≤1000)
    (hc:0≤c ∧ c≤48000000) (hr:0≤r ∧ r≤1000) (hd:0≤d ∧ d≤1000)
    (hw:-6000000≤wh ∧ wh≤6000000) (hb':-6000000≤bl ∧ bl≤6000000):
    let tr:=d*(d+1)/2
    I32 (r*l) ∧ I32 (d*a) ∧ I32 (d*(d+1)) ∧
    I32 (r*l+d*a) ∧ I32 (r*l+d*a-tr) ∧
    I32 (r*l+d*a-tr+wh) ∧ I32 (r*l+d*a-tr+wh+bl) ∧
    I32 (c+(r*l+d*a-tr+wh+bl)) := by
  have p:=bounded_mul hr hl
  have q:=bounded_mul hd ha
  have e:=triangle d (by omega)
  unfold I32 at *
  dsimp only
  omega

-- AF.cpp:145-151. Need *before* capacity filter; debt may be virtual.
theorem recover_temp (k b debt H d F G c:Int)
    (hk:0≤k ∧ k≤1000) (hb:0≤b ∧ b≤1032)
    (hd:0≤debt ∧ debt≤1000) (hH:0≤H ∧ H≤1000) (hd':0≤d ∧ d≤1000)
    (hf:0≤F ∧ F≤1000000) (hg:0≤G ∧ G≤2000000) (hc:0≤c ∧ c≤48000000):
    I32 (debt-H-b) ∧ I32 (k+b) ∧ I32 (d*(k+b)) ∧
    I32 (c+d*(k+b)) ∧ I32 (c+d*(k+b)+F) ∧
    I32 (c+d*(k+b)+F+G) := by
  have p:=bounded_mul hd' (show 0≤k+b ∧ k+b≤2032 by omega)
  unfold I32;omega

-- AF.cpp:509, C++ parses (v.base+prefix[z]) before ll penalty.
theorem ordinary_score_temp (base pr z m:Int)
    (hb:-50000000≤base ∧ base≤50000000)
    (hp:0≤pr ∧ pr≤2000000) (hz:0≤z ∧ z≤1000)
    (hm:-8000≤m ∧ m≤8000):
    I32 (base+pr)∧ I32 (z-m) ∧ I64 ((base+pr)+1099511627776*((z-m).natAbs:Int)) := by
  have a:(z-m).natAbs≤9000:=by omega
  unfold I32 I64;omega

theorem schedule_temp (n K B w mass:Int)
    (hn:0≤n ∧ n≤1000) (hk:1≤K ∧ K≤n) (hb:1≤B ∧ B≤1001)
    (hw:0≤w ∧ w≤n) (hm:0≤mass ∧ mass≤n):
    I32 (2*K) ∧ I64 (B*B) ∧ I64 (n*K) ∧ I32 (8*(1+mass)+3*w) := by
  have p:=bounded_mul (show 0≤B ∧ B≤1001 by omega) (show 0≤B ∧ B≤1001 by omega)
  have q:=bounded_mul hn (show 0≤K ∧ K≤1000 by omega)
  unfold I32 I64;omega

theorem parking_temp (k p d r a:Int)
    (hk:4≤k ∧ k≤1000) (hp:0≤p ∧ p≤1000)
    (hd:1≤d ∧ d≤1000) (hr:0≤r ∧ r≤1003) (ha:2≤a ∧ a<k):
    I32 (p+k-3) ∧ I32 (p+k-1) ∧ I32 (4*r) ∧
    I32 (k-1-d+p) ∧ I32 (a-d) := by unfold I32;omega

theorem radix_index (lo hi x:Int) (hlo:-4000≤lo) (hhi:hi≤10000)
    (h:lo≤x ∧ x≤hi):Idx (x-lo) (hi-lo+1) ∧ I32 (hi-lo+1) := by unfold Idx I32;omega

theorem entry_count_sort_range (lo hi x:Int)
    (hlo:-1000≤lo) (hhi:hi≤2000) (h:lo≤x ∧ x≤hi):
    Idx (x-lo) (hi-lo+1) ∧ I32 (hi-lo+1) := by
  unfold Idx I32;omega

#print axioms triangle
#print axioms station_temp
#print axioms chain_area_temp
#print axioms chain_fee_temp
#print axioms recover_temp
#print axioms ordinary_score_temp
#print axioms schedule_temp
#print axioms parking_temp
#print axioms radix_index
#print axioms entry_count_sort_range
end AFMachineNumeric
