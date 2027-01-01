import RunLists
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

variable {W : World} {n B : Nat} {rs : List Layer} {t : EntryState}

theorem Run.asSegment (q : Run t rs n) : ∃ u, Segment t rs u n := by
  induction q with
  | nil => exact ⟨_,.nil⟩
  | cons g _ ih =>
    obtain ⟨u,e⟩ := ih
    exact ⟨u,.cons g e⟩
#print axioms Run.asSegment

theorem below_inf {c d : Nat} (hi : n<1000) (safe : SafePrice n rs t c)
    (env : SafeList n rs) (q : Run t rs d) : c+d<infCost := by
  obtain ⟨u,e⟩ := q.asSegment
  have := (e.price env safe.1).2
  have := safe.2
  have := (int_margin n hi).1
  rw [Nat.mul_assoc 100] at this
  rw [Nat.mul_assoc 50] at *
  omega
#print axioms below_inf

theorem fallback_complete (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (hi : T.vertices.length<1000) (skip : EntryState → Nat → Prop)
    (sol : SolvesWithin T W n) :
    ∃ j, j<infCost ∧ j+T.dep W.robot≤n ∧ SolvesWithin T W (j+T.dep W.robot) := by
  obtain ⟨t,c,d,m,q,le⟩ := (solves_iff_scan vs ns va ha n).mp sol
  have offer := (entries_iff vs ns va ha skip (B:=infCost) (n:=c+d) (.inl rfl)).mpr
    ⟨t,c,d,m,q,Nat.le_refl _⟩
  obtain ⟨u,x,y,h,g,small⟩ := offer
  have safe := safe_start vs ns va ha _ _ h
  exact ⟨x+y,below_inf hi safe (safe_rows vs _) g,by omega,
    (entries_solves vs ns va ha skip (B:=infCost) (.inl rfl)).mp ⟨u,x,y,h,g,Nat.le_refl _⟩⟩
#print axioms fallback_complete
end Scan
end P2775Temporal
