import SafeFinalAccess
namespace P2775Temporal.Scan.Phys

theorem pre_price {d chain m y : Nat} (p : Bool)
    (hd : d ≤ 999) (hc : chain ≤ 998001) (hm : m ≤ 999) (hy : y ≤ 999) :
    let u := d+1+p.toNat
    let w := 2*u+chain
    let cost := w+((m:Int)-y).natAbs
    u ≤ 1001 ∧ 2*u ≤ 2002 ∧ w ≤ 1000003 ∧ cost ≤ 1001002 ∧
    Machine ((m:Int)-y) ∧ Machine (-((m:Int)-y)) ∧
    ∀ yy gg : Nat, yy ≤ 998001 → gg ≤ 998001 →
      cost+yy ≤ 1999003 ∧ cost+yy+gg ≤ 2997004 := by
  have : p.toNat ≤ 1 := by cases p <;> decide
  intro u w cost
  unfold Machine
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intros; omega
#print axioms pre_price

theorem fee_steps {v0 pref stop x y m : Nat} (hv : v0 ≤ 50000999)
    (hp : pref ≤ 7994001) (bit : stop ≤ 1) :
    let extra := stop*3+(if y=2 then 1 else 0)
    let dis := if stop≠0 ∧ x<1+stop then 2 else 0
    let rebate := if m>0 then dis else 0
    rebate ≤ extra ∧ extra ≤ 4 ∧ v0+pref ≤ 57995000 ∧
    v0+pref+extra ≤ 57995004 ∧
    (v0:Int)+pref+extra-rebate = ↑(v0+pref+extra-rebate : Nat) := by
  intro extra dis rebate
  have e : extra ≤ 4 := by unfold extra; split <;> omega
  have r : rebate ≤ extra := by
    unfold rebate dis extra
    split <;> split <;> omega
  exact ⟨r,e,by omega,by omega,by omega⟩
#print axioms fee_steps

theorem offer_steps {v a l c M : Nat} (hv : v ≤ 20000000) (ha : a ≤ 3999)
    (hl : l ≤ 3999) (hc : c ≤ 2) (hm : M ≤ 999) (need : Bool) :
    a+l ≤ 7998 ∧ v+a ≤ 20003999 ∧ v+a+l ≤ 20007998 ∧ v+a+l+c < 1000000000 ∧
    2*c+need.toNat < 6 ∧ 6*M*M ≤ 5988006 ∧
    (a+l < M → a < M ∧ l < M) ∧
    ∀ t : Nat, t < 6 → t/2 ≤ 2 ∧ t%2 ≤ 1 ∧ Machine (-(↑(t/2) : Int)) := by
  have : need.toNat ≤ 1 := by cases need <;> decide
  have := Nat.mul_le_mul (show 6*M ≤ 5994 by omega) hm
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro t _
  unfold Machine; omega
#print axioms offer_steps

theorem end_steps {answer D n : Nat} (ha : answer ≤ 1000000000) (hd : D < n)
    (hn : n < 1000) :
    Machine (-1) ∧ Machine D ∧ Machine ((answer:Int)+D) ∧
    3*n ≤ 2997 ∧ 3*n/2 ≤ 1498 ∧ 24*n ≤ 23976 ∧ n/8 ≤ 124 ∧
    ∀ k : Nat, k ≤ n → Machine ((k:Int)-1) ∧ Machine ((k:Int)+1) := by
  unfold Machine
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,fun k _ => by omega⟩
#print axioms end_steps

end P2775Temporal.Scan.Phys
