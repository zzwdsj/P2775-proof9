import AFSegmentSpace
import AFActualOrdinaryLedger
import AFSourcePriceCover
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

def i32 (x:Int):Prop := -2147483648≤x ∧ x≤2147483647
def i64 (x:Int):Prop := -9223372036854775808≤x ∧ x≤9223372036854775807

-- Native AF.cpp batch expression computes the first addition in int.
theorem ordinary_matrix_word (c pref x shift A B : Int)
    (hc:0≤c ∧ c≤60000000) (hp:0≤pref ∧ pref≤2000000)
    (hx:-2000≤x ∧ x≤2000) (hs:-3000≤shift ∧ shift≤3000)
    (ha:0≤A ∧ A≤B ∧ B≤1000) :
    let m:=x-shift
    let z:=max A (min B m)
    i32 (c+pref) ∧ i32 m ∧ i32 (z-m) ∧
      i64 (c+pref+1099511627776*((z-m).natAbs:Int)) := by
  dsimp
  have zlo:0≤max A (min B (x-shift)):=by omega
  have zhi:max A (min B (x-shift))≤1000:=by omega
  have h:(max A (min B (x-shift))-(x-shift)).natAbs≤6000:=by
    apply int_abs_bound
    · omega
    · omega
  unfold i32 i64
  omega

theorem segment_matrix_word (c p w t v n : Int)
    (hc:0≤c ∧ c≤48000000) (hp:0≤p ∧ p≤2000000)
    (hw:0≤w ∧ w≤2000000) (ht:-4000≤t ∧ t≤4000)
    (hv:0≤v ∧ v≤1000) (hn:0≤n ∧ n≤1000) :
    let r:=max 0 (min n (t-v))
    i32 (t-v) ∧ i32 (t-v-r) ∧
    i64 (c+p+1099511627776*((t-v-r).natAbs:Int)-w) := by
  dsimp
  have rlo:0≤max 0 (min n (t-v)):=by omega
  have rhi:max 0 (min n (t-v))≤1000:=by omega
  have h:((t-v-max 0 (min n (t-v))).natAbs)≤6000:=by
    apply int_abs_bound
    · omega
    · omega
  unfold i32 i64
  omega

theorem matrix_diff_word (a b d:Int) (ha:-10000000000000000≤a ∧ a≤10000000000000000)
    (hb:-10000000000000000≤b ∧ b≤10000000000000000) (hd:0≤d ∧ d≤3) :
    i64 (a-b) ∧ i64 (b+d) := by unfold i64;omega

theorem directory_machine_bounds (n k b:Nat) (hn:n≤1000) (hk:k<n+3) (hb:b<n+3):
    k*(n+3)+b<(n+3)*(n+3) ∧ (n+3)*(n+3)≤1006009 ∧
    9*(n+1)*(n+1)≤9018009 := by
  have hprod: k*(n+3)+b<(k+1)*(n+3):=by rw [Nat.add_mul];simp;omega
  have hmul:=Nat.mul_le_mul_right (n+3) (show k+1≤n+3 by omega)
  have a:=Nat.mul_le_mul (show n+3≤1003 by omega) (show n+3≤1003 by omega)
  have b:=Nat.mul_le_mul_left 9 (Nat.mul_le_mul (show n+1≤1001 by omega) (show n+1≤1001 by omega))
  rw [Nat.mul_assoc]; exact ⟨by omega,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
theorem all_work_counter_i64 {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A):
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
    let events:=exactSourceEvents G s A L
    let cs:=geometryCalls n xs events geometry
    let input:=(events.map fun e=>e.kept.length).sum
    let rows:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)<9223372036854775808 := by
  have a:=full_charge_exact_causal G vs ns va ha nmax L eq
  have b:=Nat.mul_le_mul_left 50000000 (Nat.mul_le_mul (show T.vertices.length+3≤1003 by omega) (show T.vertices.length+3≤1003 by omega))
  have bd:50000000*(T.vertices.length+3)*(T.vertices.length+3)<9223372036854775808:=by
    rw [Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt b (by omega)
  exact Nat.lt_of_le_of_lt a bd

#print axioms ordinary_matrix_word
#print axioms segment_matrix_word
#print axioms matrix_diff_word
#print axioms directory_machine_bounds
#print axioms all_work_counter_i64
end P2775Temporal.AFBridge

