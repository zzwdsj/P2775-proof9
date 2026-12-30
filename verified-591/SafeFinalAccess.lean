import SafeFinalGuards
namespace P2775Temporal.Scan.Phys

theorem scan_indices {n D i : Nat} (hi : n < 1000) (path : D < n) (pos : i ≤ D) :
    Index i (D+1) ∧ Index i (D+2) ∧ Index (i+1) (D+2) ∧
    Machine ((i:Int)-1) ∧ (0 < i → Index ((i:Int)-1) (D+1)) ∧
    (i < D → Index (i+1) (D+1) ∧ Index (i+2) (D+2)) ∧
    (0 < D → Index 1 (D+1) ∧ Index 0 (D+1)) ∧ D+2 ≤ 1000 ∧
    ∀ j : Nat, i ≤ j → j < D → j+1 ≤ D ∧ Index (j+1) (D+2) ∧
      (∀ u : Nat, i ≤ u → u ≤ j → Index u (D+1) ∧ u+1 ≤ D) := by
  unfold Machine Index
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro j a b
  exact ⟨by omega,by omega,fun u _ _ => by omega⟩
#print axioms scan_indices

theorem row_indices {sz pos h i j p k a v m : Nat}
    (cap : sz ≤ 9) (write : p ≤ j ∧ j ≤ i ∧ i ≤ sz)
    (label : a ≤ k ∧ k ≤ 999 ∧ v ≤ 1000000000 ∧ m ≤ 1000000000) :
    (pos < sz → Index pos 9 ∧ pos+1 ≤ sz) ∧ (h < sz → Index h 9 ∧ h+1 ≤ sz) ∧
    (i < sz → Index i 9 ∧ Index j 9 ∧ p+1 ≤ j+1 ∧ j+1 ≤ sz) ∧
    Machine ((k:Int)-a) ∧ Machine ((m:Int)+4) ∧
    (j < 9 → Index p 9 ∧ j+1 ≤ 9 ∧
      ∀ t : Nat, p < t → t ≤ j → Index t 9 ∧ Index ((t:Int)-1) 9) := by
  unfold Machine Index
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro hj
  exact ⟨by omega,by omega,fun t _ _ => by omega⟩
#print axioms row_indices

theorem narrow {size i c : Nat} (cap : size ≤ 72000000) (read : i ≤ size) (kept : c ≤ i) :
    Machine size ∧ (size:Int).toNat = size ∧ c ≤ size ∧
    (i < size → Index i size ∧ Index c size ∧ c+1 ≤ i+1 ∧ Machine ((c:Int)+1)) := by
  unfold Machine Index; omega
#print axioms narrow

theorem precompute {n D i q nextT nextH side flag bit : Nat}
    (hi : n < 1000) (path : D < n) (pos : i ≤ D)
    (suffix : nextT ≤ 2*(D-i) ∧ nextH ≤ (D-i)*(n+1))
    (localCap : side ≤ n ∧ flag ≤ 1 ∧ bit ≤ 1) (col : q ≤ n) :
    nextT+1+flag ≤ 2*(D+1-i) ∧ nextH+bit+side ≤ (D+1-i)*(n+1) ∧
    nextT+1+flag ≤ 1998 ∧ nextH+bit+side ≤ 999000 ∧
    Machine ((q:Int)-(1+flag)) ∧ Machine ((q:Int)-(bit+side)) ∧
    Machine ((q:Int)-(bit+side+1)) ∧ Index q (n+1) ∧ Machine ((q:Int)+1) ∧
    ∀ cap : Nat, cap ≤ n+2 → Index (max 0 ((q:Int)-cap)) (n+1) ∧
      (∀ below : Nat, below ≤ (D-i)*n → q+below ≤ (D-i+1)*n ∧ q+below ≤ 998001) := by
  have e : D+1-i = D-i+1 := by omega
  rw [e,Nat.succ_mul (D-i) (n+1)]
  have b := Nat.mul_le_mul (show D-i+1 ≤ 999 by omega) (show n+1 ≤ 1000 by omega)
  have a := Nat.mul_le_mul (show D-i+1 ≤ 999 by omega) (show n ≤ 999 by omega)
  rw [Nat.succ_mul] at a b
  unfold Machine Index
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro cap _
  refine ⟨by omega,?_⟩
  intro below _
  rw [Nat.succ_mul]; omega
#print axioms precompute

end P2775Temporal.Scan.Phys

