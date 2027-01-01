import RunDebit
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

def lastPick (t : EntryState) (m : Nat) : Pick := ⟨t.need.toNat,m,0,t.a,0⟩

def Finish (r : Layer) (t : EntryState) (n : Nat) :=
  t.l=0 ∧ t.a≤1 ∧ ∃ m : Nat,
    (m : Int)=1-t.a-t.b-own r t (lastPick t m) ∧
    m+ds r (lastPick t m)≤r.side.length ∧
    n=(r.side.take (m+ds r (lastPick t m))).sum+t.need.toNat*(r.idx-1)

theorem finish_shape (last : r.terminal=true) (h : Legal r t p) (d : Done (out r t p)) :
    t.l=0 ∧ t.a≤1 ∧ p=lastPick t p.m := by
  obtain ⟨zero,y⟩ := h.last last
  obtain ⟨a,l,_,no⟩ := d
  have use := h.use
  have bal := h.balance
  rw [no] at bal
  simp only [Bool.toNat_false] at bal
  have lock := l
  simp [out,zero] at lock
  have et : p.give=t.need.toNat := by omega
  have ex : p.x=t.a := by omega
  refine ⟨by omega,by omega,?_⟩
  cases p
  simp only [lastPick] at *
  rw [et,zero,ex,y]
#print axioms finish_shape

theorem finish_iff (last : r.terminal=true) : Run t [r] n ↔ Finish r t n := by
  constructor
  · intro g
    cases g with
    | @cons _ _ p _ _ h tail =>
      cases tail with
      | nil d =>
        obtain ⟨l,a,eq⟩ := finish_shape last h d
        refine ⟨l,a,p.m,?_,?_,?_⟩
        · have b := d.2.2.1
          rw [eq] at b
          simp only [out,lastPick] at b ⊢
          omega
        · have c := h.capacity
          rw [eq] at c
          exact c
        · have z : cut (out r t p)=0 := by
            simp [cut,d.1,d.2.1,d.2.2.1]
          rw [z,eq]
          simp [localFee,lastPick]
  · rintro ⟨l,a,m,b,c,rfl⟩
    have legal : Legal r t (lastPick t m) :=
      ⟨Nat.le_refl _,c,Nat.zero_le _,Nat.zero_le _,fun _ => ⟨rfl,rfl⟩,Nat.le_refl _,a,Nat.zero_le _⟩
    have d : Done (out r t (lastPick t m)) := by
      refine ⟨by simp [out,lastPick],by simp [out,lastPick,l],?_,?_⟩
      · simp only [out,lastPick] at b ⊢
        omega
      · cases e : t.need <;> simp [out,lastPick,e]
    have z : cut (out r t (lastPick t m))=0 := by simp [cut,d.1,d.2.1,d.2.2.1]
    have run := Run.cons legal (Run.nil d)
    rw [z] at run
    simpa [localFee,lastPick] using run
#print axioms finish_iff

theorem terminal_row (T : RootedTree) (s : Nat) (A : Holes) (t : EntryState) (n : Nat) :
    Run t [row T s A (T.dep s)] n ↔ Finish (row T s A (T.dep s)) t n :=
  finish_iff (by simp [row])
#print axioms terminal_row

end Scan
end P2775Temporal
