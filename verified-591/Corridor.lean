import WalkChoice
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

theorem tri_le (bit : d≤1) (hy : y≤n) : tri (d+y)≤d+n*d+tri y := by
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · simp
  · rw [Nat.add_comm 1 y,tri,Nat.mul_one]; omega
#print axioms tri_le

theorem Run.to_sweep (run : Run (lockMore t z) (cs++rs) n) (pos : 0<i)
    (order : Consecutive i (cs++rs)) (plain : ∀ r∈cs, Plain r) :
    ∃ y m, y≤cs.length ∧ Run (lockMore (sweep true t cs).1 (z+y)) rs m ∧
      (sweep true t cs).2+cs.length*z+tri y+m≤n := by
  induction cs generalizing t i n z with
  | nil => exact ⟨0,n,Nat.le_refl _,by simpa [sweep] using run,by simp [sweep,tri]⟩
  | cons r cs ih =>
    rw [List.cons_append] at run order
    obtain ⟨rfl,o⟩ := consecutive_cons.mp order
    obtain ⟨d,k,bit,tail,le⟩ := run.greedy (plain _ (.head _)) pos o
    let g := takeReal true r t
    let v := walkNext r t g
    have eq : walkNext r (lockMore t z) (takeReal true r (lockMore t z))=lockMore v z := by
      simpa [v,g] using walk_lock r t (takeReal true r t) 0 z
    rw [eq,(lock_add _ _ _).1] at tail
    rw [eq,(lock_add _ _ 0).2] at le
    obtain ⟨y,m,hy,q,low⟩ := ih tail (by omega) o (fun r h => plain _ (.tail _ h))
    rw [Nat.add_assoc] at q
    refine ⟨d+y,m,by simp; omega,q,?_⟩
    change g*(r.idx-1)+(cut v+z)+d+k≤n at le
    rw [sweep,List.length_cons,Nat.succ_mul]
    change g*(r.idx-1)+cut v+(sweep true v cs).2+(cs.length*z+z)+tri (d+y)+m≤n
    rw [Nat.mul_add] at low
    have := tri_le bit hy
    omega
#print axioms Run.to_sweep

theorem sweep_build (f : Bool) (plain : ∀ r∈cs, Plain r) (hy : y≤cs.length)
    (tail : Run (lockMore (sweep f t cs).1 y) rs m) :
    Run t (cs++rs) ((sweep f t cs).2+tri y+m) := by
  have w := sweep_walk f t plain
  have q := w.build (z:=0) hy (rs:=rs) (m:=m) (by simpa using tail)
  simpa [lockMore] using q
#print axioms sweep_build

theorem Walk.paid (w : Walk t cs u n) (ne : cs≠[]) : cut u≤n := by
  induction w with
  | nil => contradiction
  | @cons r t d cs u n _ _ _ w ih =>
    by_cases e : cs = ([] : List Layer)
    · subst_vars; cases w; omega
    · have := ih e; omega
#print axioms Walk.paid

def preSave (f : Bool) (t : EntryState) (cs : List Layer) (y : Nat) :=
  (sweep f t cs).2-cut (sweep f t cs).1+y*(y-1)/2

theorem save_once (f : Bool) (t : EntryState) (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) (y : Nat) :
    preSave f t cs y+cut (lockMore (sweep f t cs).1 y)=(sweep f t cs).2+tri y := by
  have := (sweep_walk f t plain).paid ne
  rw [preSave,(lock_add _ _ 0).2,tri_save]
  omega
#print axioms save_once

def Batch (t : EntryState) (cs : List Layer) (u : EntryState) (d : Nat) :=
  ∃ f y, y≤cs.length ∧ u=lockMore (sweep f t cs).1 y ∧ d=preSave f t cs y+cut u

theorem corridor_iff (pos : 0<i) (order : Consecutive i (cs++rs))
    (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) :
    (∃ d, Run t (cs++rs) d ∧ d≤n) ↔ ∃ u d m, Batch t cs u d ∧ Run u rs m ∧ d+m≤n := by
  constructor
  · rintro ⟨d,q,le⟩
    have h : Run (lockMore t 0) (cs++rs) d := by simpa [lockMore] using q
    obtain ⟨y,m,hy,tail,low⟩ := h.to_sweep pos order plain
    simp only [Nat.zero_add,Nat.mul_zero,Nat.add_zero] at tail low
    exact ⟨_,_,_,⟨true,y,hy,rfl,(save_once true t plain ne y).symm⟩,tail,by omega⟩
  · rintro ⟨_,_,m,⟨f,y,hy,rfl,rfl⟩,tail,le⟩
    rw [save_once f t plain ne] at le
    exact ⟨_,sweep_build f plain hy tail,le⟩
#print axioms corridor_iff

end Scan
end P2775Temporal
