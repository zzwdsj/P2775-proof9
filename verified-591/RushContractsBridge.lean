import RushContractsTree
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
variable {T : RootedTree} {W : World} {a : ForwardTables}

theorem rushCmpBridge (x y : Vectors) :
    (cmp3 (triple x) (triple y) = .lt ↔ rushLess x y) ∧
    (cmp3 (triple x) (triple y) = .gt ↔ rushLess y x) :=
  ⟨(rushTupleOrder x y).1,(rushTupleOrder x y).2.1⟩
#print axioms rushCmpBridge

theorem rushVecTrans {x y z : List Nat} (a : rushVecLT x y) (b : rushVecLT y z) :
    rushVecLT x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp [rushVecLT] at *
  | cons u us ih =>
    cases y with
    | nil => contradiction
    | cons v vs =>
      cases z with
      | nil => contradiction
      | cons w ws =>
        rw [rushVecLT] at a b ⊢
        rcases a with h|⟨h,t⟩ <;> rcases b with k|⟨k,s⟩
        · exact Or.inl (Nat.lt_trans h k)
        · exact Or.inl (k ▸ h)
        · exact Or.inl (h.symm ▸ k)
        · exact Or.inr ⟨h.trans k,ih t s⟩
#print axioms rushVecTrans

theorem rushLessTrans {x y z : Vectors} (a : rushLess x y) (b : rushLess y z) : rushLess x z := by
  unfold rushLess at *
  rcases a with h|⟨h,t⟩ <;> rcases b with k|⟨k,s⟩
  · exact Or.inl (Nat.lt_trans h k)
  · exact Or.inl (by rw [← k]; exact h)
  · exact Or.inl (by rw [h]; exact k)
  · refine Or.inr ⟨h.trans k,?_⟩
    rcases t with u|⟨u,f⟩ <;> rcases s with v|⟨v,g⟩
    · exact Or.inl (rushVecTrans u v)
    · exact Or.inl (by rw [← v]; exact u)
    · exact Or.inl (by rw [u]; exact v)
    · exact Or.inr ⟨u.trans v,rushVecTrans f g⟩
#print axioms rushLessTrans

-- Aggregate over every attempted seed with the supplied comparison stream, not treeRefs.
theorem rushAttemptBill (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (refs : References j) (calls : Seed → List (Bool × Vectors))
    (matchOps : ∀ z∈actualSeeds j a, (calls z).map Prod.snd=bindPath j a refs z) :
    ((actualSeeds j a).map (fun z => 2*payload j z +
      ((calls z).map (rushDirected (seedVectors j z))).sum)).sum ≤ 4*keyTotal j (bindPath j a refs) := by
  rw [← key_debit j u refs]
  apply Nat.le_trans _ (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _))
  unfold executedKeys
  generalize actualSeeds j a = seeds at matchOps ⊢
  induction seeds with
  | nil => simp
  | cons z zs ih =>
    have h := rushBill (seedVectors j z) (calls z)
    rw [matchOps z (.head _)] at h
    specialize ih (fun k m => matchOps k (.tail _ m))
    simp only [List.map_cons,List.sum_cons]
    rw [Nat.mul_add 4]
    exact Nat.add_le_add h ih
#print axioms rushAttemptBill

end P2775Temporal.Scan.FinalIntegration
