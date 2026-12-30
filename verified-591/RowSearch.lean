import ScanBudget
import FrontWindow
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}

variable {k cap : Nat} {x y z : Label} {L H : List Label}

def Rising (L : List Label) := L.Pairwise fun x y => x.1<y.1 ∧ x.2<y.2
def Central (k : Nat) (x : Label) := 2≤x.1 ∧ 3≤k-x.1
def Dominates (y x : Label) := x.1≤y.1 ∧ y.2≤x.2

-- Closure also permits a cheap boundary witness when the old middle
-- minimum has itself been removed by ordinary dominance.
def Represents (k : Nat) (y x : Label) :=
  Dominates y x ∨ (Central k x ∧ 2≤y.1 ∧ y.2+4≤x.2)

theorem Represents.trans (h : Represents k z y) (g : Represents k y x) :
    Represents k z x := by
  unfold Represents Dominates Central at *
  omega
#print axioms Represents.trans

def firstAt (L : List Label) (a : Nat) := L.find? fun z => decide (a≤z.1)

theorem Rising.first (ord : Rising L) (atPos : firstAt L a=some y) :
    y∈L ∧ a≤y.1 ∧ ∀ x∈L, a≤x.1 → y.1≤x.1 ∧ y.2≤x.2 := by
  have mem := List.mem_of_find?_eq_some atPos
  obtain ⟨ay,U,V,rfl,before⟩ := List.find?_eq_some_iff_append.mp atPos
  refine ⟨mem,of_decide_eq_true ay,?_⟩
  intro x mx ax
  rcases List.mem_append.mp mx with mu|mv
  · have h := before _ mu
    simp [ax] at h
  · rcases List.mem_cons.mp mv with rfl|m
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · obtain ⟨l,r⟩ := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 x m
      exact ⟨Nat.le_of_lt l,Nat.le_of_lt r⟩
#print axioms Rising.first

def rejected (L : List Label) (x : Label) : Bool :=
  match firstAt L x.1 with
  | none => false
  | some y => decide (y.2≤x.2)

theorem Rising.reject (ord : Rising L) : rejected L x=true ↔ ∃ y∈L, Dominates y x := by
  unfold rejected
  cases h : firstAt L x.1 with
  | none =>
    have no := List.find?_eq_none.mp h
    refine ⟨by simp,?_⟩
    rintro ⟨y,my,d⟩
    exact False.elim (no _ my (decide_eq_true d.1))
  | some y =>
    obtain ⟨my,le,first⟩ := ord.first h
    simp only [decide_eq_true_eq]
    refine ⟨fun cost => ⟨y,my,le,cost⟩,?_⟩
    rintro ⟨z,mz,d⟩
    exact Nat.le_trans (first z mz d.1).2 d.2
#print axioms Rising.reject

def middleMin (cap k : Nat) (L : List Label) :=
  match firstAt L 2 with
  | none => cap
  | some y => if 3≤k-y.1 then min cap y.2 else cap

theorem Rising.minimum (ord : Rising L) (cap k : Nat) :
    (∀ y∈L, Central k y → middleMin cap k L≤y.2) ∧
    (middleMin cap k L=cap ∨ ∃ y∈L, Central k y ∧ y.2=middleMin cap k L) := by
  unfold middleMin
  cases h : firstAt L 2 with
  | none =>
    exact ⟨fun y my c => False.elim ((List.find?_eq_none.mp h) _ my (decide_eq_true c.1)),.inl rfl⟩
  | some y =>
    obtain ⟨my,lo,first⟩ := ord.first h
    dsimp only
    split
    · rename_i hi
      refine ⟨fun z mz c => Nat.le_trans (Nat.min_le_right _ _) (first z mz c.1).2,?_⟩
      by_cases le : cap≤y.2
      · exact .inl (Nat.min_eq_left le)
      · exact .inr ⟨_,my,⟨lo,hi⟩,(Nat.min_eq_right (by omega)).symm⟩
    · refine ⟨?_,.inl rfl⟩
      intro z mz c
      have := (first z mz c.1).1
      have := c.2
      omega
#print axioms Rising.minimum

def threshold (cap k : Nat) (L : List Label) (x : Label) :=
  if 2≤x.1 ∧ 3≤k-x.1 then min x.2 (middleMin cap k L) else middleMin cap k L

theorem Rising.floor (ord : Rising L) (cap k : Nat) (x : Label) :
    (∀ y∈x::L, Central k y → threshold cap k L x≤y.2) ∧
    (threshold cap k L x=cap ∨ ∃ y∈x::L, Central k y ∧ y.2=threshold cap k L x) := by
  obtain ⟨lo,w⟩ := ord.minimum cap k
  constructor
  · intro y m c
    unfold threshold
    rcases List.mem_cons.mp m with rfl|m
    · exact by rw [if_pos (show 2≤y.1 ∧ 3≤k-y.1 from c)]; exact Nat.min_le_left _ _
    · have := lo y m c
      split
      · exact Nat.le_trans (Nat.min_le_right _ _) this
      · exact this
  · unfold threshold
    by_cases h : 2≤x.1 ∧ 3≤k-x.1 ∧ x.2≤middleMin cap k L
    · exact .inr ⟨x,.head _,⟨h.1,h.2.1⟩,by rw [if_pos ⟨h.1,h.2.1⟩,Nat.min_eq_left h.2.2]⟩
    · have eq : threshold cap k L x=middleMin cap k L := by
        unfold threshold
        split
        · exact Nat.min_eq_right (by omega)
        · rfl
      rcases w with e|⟨y,m,c,cost⟩
      · exact .inl (eq.trans e)
      · exact .inr ⟨_,.tail _ m,c,cost.trans eq.symm⟩
#print axioms Rising.floor

end Scan
end P2775Temporal
