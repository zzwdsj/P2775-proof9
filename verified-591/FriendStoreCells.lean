import StoreAdvance
namespace P2775Temporal.Scan.Phys
abbrev Mem := Nat → Option Label
def put (v : Mem) (i : Nat) (x : Label) : Mem := fun j => if j=i then some x else v j
def Span (v : Mem) : Nat → List Label → Prop
 | _,[] => True
 | i,x::xs => i<9 ∧ v i=some x ∧ Span v (i+1) xs
variable {v w : Mem} {i j n : Nat} {x : Label} {L R : List Label}

theorem span_congr (h : Span v i L) (eq : ∀ a, i≤a → a<i+L.length → w a=v a) :
    Span w i L := by
  induction L generalizing i with
  | nil => trivial
  | cons y l ih =>
    rw [Span] at h ⊢
    rw [List.length_cons] at eq
    exact ⟨h.1,(eq i (by omega) (by omega)).trans h.2.1,
      ih h.2.2 (fun a b c => eq a (by omega) (by omega))⟩
#print axioms span_congr

theorem span_append : Span v i (L++R) ↔ Span v i L ∧ Span v (i+L.length) R := by
  induction L generalizing i with
  | nil => simp [Span]
  | cons y l ih =>
    simp only [List.cons_append,Span,ih,List.length_cons]
    rw [show i+1+l.length=i+(l.length+1) by omega]
    simp [and_assoc]
#print axioms span_append

def seek (v : Mem) (a : Nat) : Nat → Nat → Option (Option Label)
  | _,0 => some none
  | i,n+1 => if i<9 then do
      let y ← v i
      if y.1<a then seek v a (i+1) n else some (some y)
    else none

theorem seek_ok (a : Nat) (h : Span v i L) :
    seek v a i L.length=some (firstAt L a) := by
  induction L generalizing i with
  | nil => rfl
  | cons y l ih =>
    rw [Span] at h
    simp only [List.length_cons,seek,if_pos h.1,h.2.1]
    by_cases e : y.1<a
    · simpa [firstAt,e,Nat.not_le.mpr e] using ih h.2.2
    · simp [firstAt,e,Nat.le_of_not_lt e]
#print axioms seek_ok

def leftOf (x : Label) (L : List Label) := L.filter fun z => decide (z.1<x.1)
def rightOf (x : Label) (L : List Label) := L.filter fun z => decide (x.1≤z.1)
theorem partition (ord : Rising L) : leftOf x L ++ rightOf x L=L := by
  induction L with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨b,t⟩ := List.pairwise_cons.mp ord
    by_cases e : y.1<x.1
    · simp [leftOf,rightOf,e,Nat.not_le.mpr e] at *
      exact ih t
    · have no : leftOf x l=[] := List.filter_eq_nil_iff.mpr (by
        intro z m; have := (b z m).1; simp; omega)
      have eq := ih t
      rw [no,List.nil_append] at eq
      unfold leftOf rightOf at *
      simp [e,Nat.le_of_not_lt e,no,eq]
#print axioms partition
end P2775Temporal.Scan.Phys
