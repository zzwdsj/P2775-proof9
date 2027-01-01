import InitSlots
namespace P2775Temporal
namespace Scan
variable {M : Nat} {L : Calls} {t : EntryState} {c : Nat}

def putEntry (M : Nat) (a : Nat → Nat) (v : EntryState × Nat) (i : Nat) :=
  if initId M v.1=i then min (a i) v.2 else a i

def fillInit (M : Nat) (L : Calls) := L.foldl (putEntry M) (fun _ => infCost)

theorem fill_le (M : Nat) (L : Calls) (a : Nat → Nat) (i c : Nat) :
    L.foldl (putEntry M) a i≤c ↔ a i≤c ∨ ∃ t v, (t,v)∈L ∧ initId M t=i ∧ v≤c := by
  induction L generalizing a with
  | nil => simp
  | cons x l ih =>
    rcases x with ⟨t,v⟩
    rw [List.foldl_cons,ih]
    simp only [putEntry,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (le|⟨u,w,m,e,b⟩)
      · by_cases h : a i≤c
        · exact .inl h
        split at le
        · rename_i e
          exact .inr ⟨t,v,.inl ⟨rfl,rfl⟩,e,by omega⟩
        contradiction
      exact .inr ⟨u,w,.inr m,e,b⟩
    · rintro (h|⟨u,w,(⟨rfl,rfl⟩|m),e,b⟩)
      · exact .inl (by split <;> omega)
      · exact .inl (by rw [if_pos e]; omega)
      exact .inr ⟨u,w,m,e,b⟩
#print axioms fill_le

def InitOK (M : Nat) (L : Calls) := ∀ t c, (t,c)∈L → InBox M t ∧ c<infCost

theorem init_min (ok : InitOK M L) (h : InBox M t) :
    fillInit M L (initId M t)<infCost ∧ fillInit M L (initId M t)=c ↔
      cheapest (pricesOf L) t c := by
  let z := fillInit M L (initId M t)
  have le (v) (m : (t,v)∈L) : z≤v :=
    (fill_le M L _ _ _).mpr (.inr ⟨t,v,m,rfl,Nat.le_refl _⟩)
  have mem (small : z<infCost) : (t,z)∈L := by
    have g := (fill_le M L (fun _ => infCost) (initId M t) z).mp (Nat.le_refl _)
    obtain ⟨u,v,m,e,b⟩ := g.resolve_left (by omega)
    obtain rfl := init_inj (ok _ _ m).1 h e
    rwa [show z=v by have := le v m; omega]
  constructor
  · rintro ⟨small,rfl⟩
    exact ⟨mem small,le⟩
  · rintro ⟨m,least⟩
    have small := Nat.lt_of_le_of_lt (le _ m) (ok _ _ m).2
    exact ⟨small,Nat.le_antisymm (le _ m) (least _ (mem small))⟩
#print axioms init_min
end Scan
end P2775Temporal
