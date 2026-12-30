import SafeFinalGuards
namespace P2775Temporal.Scan.Phys

theorem station_pre {a l v need give real center stop x y i holes tasks C : Nat} {b : Int}
    (key : a+l ≤ 999 ∧ -999 ≤ b ∧ b ≤ 999) (price : v ≤ 50000000)
    (bits : give ≤ need ∧ need ≤ 1 ∧ real ≤ center ∧ center ≤ 1 ∧ stop ≤ 1)
    (idx : 1 ≤ i ∧ i ≤ 999) (sizes : holes ≤ 999 ∧ tasks ≤ 999 ∧ C ≤ 999)
    (picks : x ≤ min a (1+stop) ∧ y ≤ 1+stop) :
    let dc := min give real
    let ds := give-dc
    let own := center-dc
    let avail := (holes:Int)-(need-give:Nat)
    let cnt := 1+stop
    let K := a+l-x+y
    let b0 := b+own-cnt+x
    let lo := max 0 (-avail-b0)
    let hi := min ((C:Int)-ds) ((tasks:Int)-K-b0)
    let v0 := v+give*(i-1)
    dc ≤ give ∧ dc ≤ center ∧ ds ≤ 1 ∧ own ≤ 1 ∧ Machine avail ∧
    give*(i-1) ≤ 999 ∧ v0 ≤ 50000999 ∧ stop*l ≤ 999 ∧ a-x+stop*l ≤ K ∧
    K ≤ 1001 ∧ Machine (b+own) ∧ Machine (b+own-cnt) ∧ Machine b0 ∧
    Machine (-avail) ∧ Machine (-avail-b0) ∧ Machine lo ∧
    Machine ((C:Int)-ds) ∧ Machine ((tasks:Int)-K) ∧ Machine ((tasks:Int)-K-b0) ∧
    Machine hi ∧ ∀ m : Int, lo ≤ m → m ≤ hi →
      Index (m+ds) (C+1) ∧ Machine (m+1) ∧ Machine (b0+m) ∧
      -avail ≤ b0+m ∧ K+(b0+m) ≤ tasks := by
  intro dc ds own avail cnt K b0 lo hi v0
  have := Nat.mul_le_mul (show give ≤ 1 by omega) (show i-1 ≤ 999 by omega)
  have := Nat.mul_le_mul bits.2.2.2.2 (show l ≤ 999 by omega)
  have := Nat.mul_le_mul_right l bits.2.2.2.2
  simp only [Nat.one_mul] at *
  unfold Machine Index
  dsimp only [dc,ds,own,avail,cnt,K,b0,lo,hi,v0]
  have hx := Nat.le_trans picks.1 (Nat.min_le_left _ _)
  have d : dc ≤ give ∧ dc ≤ center := ⟨Nat.min_le_left _ _,Nat.le_trans (Nat.min_le_right _ _) bits.2.2.1⟩
  repeat' apply And.intro
  all_goals intros; omega
#print axioms station_pre

end P2775Temporal.Scan.Phys


