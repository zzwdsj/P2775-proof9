import SafeFinalGuards
namespace P2775Temporal.Scan.Phys

theorem corridor_pre {a l r n sum need give bonus tasks : Nat} {b : Int}
    (key : a+l ≤ n ∧ -(n:Int) ≤ b ∧ b ≤ n)
    (size : 1 ≤ r ∧ r ≤ n ∧ n ≤ 999) (counts : sum ≤ r ∧ tasks ≤ n)
    (bits : give ≤ need ∧ need ≤ 1 ∧ bonus ≤ 1) :
    let A := max ((a:Int)-r) 0
    let B := b+sum+bonus-give-r+min a r
    let lim := min (r:Int) ((tasks:Int)-A-l-max 0 B)
    Machine ((a:Int)-r) ∧ Machine (b+sum) ∧ Machine (b+sum+bonus) ∧
    Machine (b+sum+bonus-give) ∧ Machine (b+sum+bonus-give-r) ∧
    Machine B ∧ Machine (-B) ∧ Machine ((tasks:Int)-A) ∧ Machine ((tasks:Int)-A-l) ∧
    Machine ((tasks:Int)-A-l-max 0 B) ∧ Machine lim ∧
    Machine (max 0 (-B)+need) ∧ Machine (max 0 (-B)+need-give) ∧
    3*(r+1)*(2*n+1) ≤ 5997000 ∧
    ∀ y : Nat, (y:Int) ≤ lim → y ≤ r ∧ 0 ≤ A+l+y ∧ A+l+y+max 0 B ≤ tasks ∧ y+1 ≤ 1000 := by
  intro A B lim
  have ha : 0 ≤ A ∧ A ≤ 999 := by unfold A; omega
  have hb : -2000 ≤ B ∧ B ≤ 3000 := by
    have := Nat.min_le_right a r
    unfold B; omega
  have hm : 0 ≤ max 0 B ∧ max 0 B ≤ 3000 := by omega
  have he : -5000 ≤ lim ∧ lim ≤ r ∧ lim ≤ (tasks:Int)-A-l-max 0 B := by unfold lim; omega
  have := Nat.mul_le_mul (show 3*(r+1) ≤ 3000 by omega) (show 2*n+1 ≤ 1999 by omega)
  unfold Machine
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
#print axioms corridor_pre

end P2775Temporal.Scan.Phys
