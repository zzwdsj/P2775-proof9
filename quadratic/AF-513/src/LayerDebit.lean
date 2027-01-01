import TreeLayers
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

-- Index zero represents no probe debit. Positive indices are genuine projections.
inductive Debt (T : RootedTree) (s : Nat) (A : Holes) : Bool → Holes → Nat → Nat → Prop where
  | none : Debt T s A false A 0 0
  | give {v} : A (T.par s)=false → A v=true → 0<level T s v →
      FirstReal T s A v →
      Debt T s A true (seeded A (T.par s) v) (level T s v-1+radial T s v) (level T s v)

theorem debt_exists (h : RealDebit T s A need E d) :
    ∃ j, Debt T s A need E d j := by
  cases h with
  | none => exact ⟨_,.none⟩
  | give b f h g => exact ⟨_,.give b f h g⟩
#print axioms debt_exists

def pending (j i : Nat) := decide (i≤j)
def giveAt (j i : Nat) := if i=j then 1 else 0

theorem Debt.ends (h : Debt T s A need E d j) (vs : T.valid s) :
    pending j 1=need ∧ pending j (T.dep s+1)=false ∧ j≤T.dep s := by
  cases h with
  | none => simp [pending]
  | @give v b f pos g =>
    have := level_cap vs v
    simp only [pending,decide_eq_true_eq,decide_eq_false_iff_not]
    exact ⟨pos,by omega,this⟩
#print axioms Debt.ends

theorem pending_step (ht : t.need=pending j i) (hp : p.give=giveAt j i) (r : Layer) :
    p.give≤t.need.toNat ∧ (out r t p).need=pending j (i+1) := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · simp [out,ht,hp,pending,giveAt,Nat.ne_of_lt lt,Nat.le_of_lt lt,show i+1≤j by omega]
  · simp [out,ht,hp,pending,giveAt,eq]
  · simp [out,ht,hp,pending,giveAt,Nat.ne_of_gt gt,Nat.not_le_of_lt gt,show ¬i+1≤j by omega]
#print axioms pending_step

theorem center_level (vs : T.valid s) (hi : i≤T.dep s) :
    level T s (ascent T s i)=i ∧ radial T s (ascent T s i)=0 := by
  have eq : level T s (ascent T s i)=i := spine_project (ascent_spine vs) hi
  exact ⟨eq,by simp [radial,eq,CutTree.distance,dist_diag]⟩
#print axioms center_level

theorem Debt.center (h : Debt T s A need E d j) (vs : T.valid s) (lo : 0<i) (hi : i≤T.dep s)
    (ht : t.need=pending j i) (hp : p.give=giveAt j i) :
    own (row T s A i) t p = (E (ascent T s i)).toNat := by
  have ci := (center_level vs hi).1
  cases h with
  | none =>
    have nz : i≠0 := by omega
    cases b : A (ascent T s i) <;> simp [own,row,dc,ht,hp,pending,giveAt,nz,b,show ¬i≤0 by omega]
  | @give v hw hv pos first =>
    by_cases eq : i=1
    · subst i
      have ne : T.par s≠v := by intro h; rw [← h,hw] at hv; contradiction
      simp [own,row,dc,ht,hp,pending,ascent,hw,seeded,shift,ne,show 1≤level T s v from pos]
    have ne : ascent T s i≠T.par s := by
      have w : level T s (T.par s)=1 := (center_level vs (i:=1) (by omega)).1
      intro e
      rw [e,w] at ci
      omega
    by_cases same : ascent T s i=v
    · have e : i=level T s v := by rw [← same,ci]
      simp [own,row,dc,hp,giveAt,e.symm,same,hv,seeded,shift]
    have diff : A (ascent T s i)=true → i≠level T s v :=
      fun f e => same (first i lo (Nat.le_of_eq e) f)
    cases b : A (ascent T s i) with
    | false => simp [own,row,dc,eq,b,seeded,shift,same,ne]
    | true => simp [own,row,dc,eq,hp,giveAt,diff b,b,seeded,shift,same,ne]
#print axioms Debt.center

end Scan
end P2775Temporal
