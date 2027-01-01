import AFQuadraticTotal
import AFActualOrdinaryLedger
import AFCausalWriteSpace
namespace AFMachineAudit
def I32 (x:Int):Prop := -2147483648≤x ∧ x≤2147483647
def I64 (x:Int):Prop := -9223372036854775808≤x ∧ x≤9223372036854775807
def Idx (i len:Int):Prop := 0≤i ∧ i<len
theorem int32_small {x:Int} (h:-2000000000≤x ∧ x≤2000000000):I32 x := by unfold I32;omega
theorem bounded_mul {a b A B:Int} (ha:0≤a ∧ a≤A) (hb:0≤b ∧ b≤B):0≤a*b ∧ a*b≤A*B := by
  exact ⟨Int.mul_nonneg ha.1 hb.1,Int.le_trans (Int.mul_le_mul_of_nonneg_right ha.2 hb.1) (Int.mul_le_mul_of_nonneg_left hb.2 (by omega))⟩

theorem directory_index (n k b:Int) (hn:0≤n ∧ n≤1000)
  (hk:Idx k (n+3)) (hb:Idx b (n+3)) :
  Idx (k*(n+3)+b) ((n+3)*(n+3)) ∧ I32 ((n+3)*(n+3)) ∧ I32 (k*(n+3)+b) := by
  unfold Idx at *
  have m:=bounded_mul (show 0≤k ∧ k≤n+2 by omega) (show 0≤n+3 ∧ n+3≤n+3 by omega)
  have p:=bounded_mul (show 0≤n+3 ∧ n+3≤1003 by omega) (show 0≤n+3 ∧ n+3≤1003 by omega)
  have id: (n+3)*(n+3)=(n+2)*(n+3)+(n+3):=by
    rw [Int.add_mul,Int.add_mul];omega
  unfold I32
  omega

theorem trim_index (n k b:Int) (hn:0≤n ∧ n≤1000)
    (hk:0≤k ∧ k≤n) (hb:0≤b ∧ b≤n) : Idx (n+k-b) (2*n+1) ∧ I32 (2*n+1) := by
  unfold Idx I32;omega

theorem directory_slots (a l cost:Int) (ha:0≤a) (hl:0≤l) :
    let cat:=if a≤1 then a else if l≤2 then 2+l else 5
    let q:=if cat=5 then cat+cost%4 else cat
    Idx q 9 := by
  dsimp only
  have r:0≤cost%4 ∧ cost%4<4:=⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  unfold Idx
  by_cases h:a≤1
  · simp [h];split <;> omega
  · by_cases h2:l≤2
    · simp [h,h2];split <;> omega
    · simp [h,h2];omega

theorem packed_vector_count (n entries j:Int) (hn:0≤n ∧ n≤1000)
    (he:0≤entries ∧ entries≤9*(n+3)*(n+3)) (hj:0≤j ∧ j≤5*entries) :
    I32 entries ∧ I32 j ∧ j≤45270405 := by
  have m:=bounded_mul (show 0≤n+3 ∧ n+3≤1003 by omega) (show 0≤n+3 ∧ n+3≤1003 by omega)
  rw [Int.mul_assoc] at he
  unfold I32
  omega

theorem selector_step_range (nr step szst i:Int)
    (hn:0≤nr ∧ nr≤45270405) (hs:0<step ∧ step≤2*nr)
    (h:0≤szst ∧ step*szst≤nr) (hi:0≤i ∧ i<nr):
    I32 (2*step) ∧ I32 (step*szst-1) ∧ I32 (i+2*step) := by
  have nn:=Int.mul_nonneg (show 0≤step by omega) h.1
  unfold I32;omega

theorem price_abs_range (t r:Int) (ht:-8000≤t ∧ t≤8000) (hr:0≤r ∧ r≤4000):
    0≤ (t-r).natAbs ∧ (t-r).natAbs≤12000 := by omega

theorem ll_price (pr t r cost:Int)
    (hp:-10000000≤pr ∧ pr≤10000000) (hc:0≤cost ∧ cost≤50000000)
    (ht:-8000≤t ∧ t≤8000) (hr:0≤r ∧ r≤4000) :
    I64 (pr+1099511627776*((t-r).natAbs:Int)) ∧
    I64 (cost+pr+1099511627776*((t-r).natAbs:Int)) := by
  have h:=price_abs_range t r ht hr
  unfold I64; omega

theorem price_difference (p q:Int)
    (hp:-100000000≤p ∧ p≤14000000000000000)
    (hq:-100000000≤q ∧ q≤14000000000000000):
    I64 (p-q) ∧ I64 (p+3) ∧ I64 (q+3) := by unfold I64;omega

theorem counter_bound (n cnt:Int) (hn:0≤n ∧ n≤1000)
    (hc:0≤cnt ∧ cnt≤50000000*(n+3)*(n+3)):
    I64 cnt := by
  have m:=bounded_mul (show 0≤n+3 ∧ n+3≤1003 by omega) (show 0≤n+3 ∧ n+3≤1003 by omega)
  rw [Int.mul_assoc] at hc
  unfold I64;omega

#print axioms bounded_mul
#print axioms directory_index
#print axioms trim_index
#print axioms directory_slots
#print axioms packed_vector_count
#print axioms selector_step_range
#print axioms price_abs_range
#print axioms ll_price
#print axioms price_difference
#print axioms counter_bound
end AFMachineAudit
