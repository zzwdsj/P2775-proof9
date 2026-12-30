import CorridorLoops
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {i u j : Nat} {cs : List Layer} {t : EntryState} {f : Bool}

-- The exclusive end i+r is j+1. A failed search returns that end.
def cppFirst : Nat → List Layer → Nat
  | u,[] => u
  | u,r::rs => if r.realHole then u else cppFirst (u+1) rs

theorem cpp_first (o : Consecutive i cs) :
    i ≤ cppFirst i cs ∧ cppFirst i cs ≤ i+cs.length ∧
    (cppFirst i cs < i+cs.length ↔ cs.any Layer.realHole=true) ∧
    (cs.any Layer.realHole=true → cppFirst i cs-1=firstFee cs) := by
  induction cs generalizing i with
  | nil => simp [cppFirst]
  | cons r rs ih =>
    obtain ⟨e,ord⟩ := consecutive_cons.mp o
    obtain ⟨a,b,c,d⟩ := ih ord
    cases h : r.realHole with
    | true => simp [cppFirst,firstFee,h,e]
    | false =>
      simp only [cppFirst,firstFee,h,Bool.false_eq_true,if_false,List.any_cons,
        Bool.false_or,List.length_cons]
      rw [show i+(rs.length+1)=i+1+rs.length by omega]
      exact ⟨by omega,b,c,d⟩
#print axioms cpp_first

theorem cpp_no_first (o : Consecutive i cs) (no : cs.any Layer.realHole=false) :
    cppFirst i cs=i+cs.length := by
  obtain ⟨_,a,b,_⟩ := cpp_first o
  have : ¬cppFirst i cs<i+cs.length := by simp [b,no]
  omega
#print axioms cpp_no_first

def cppGives (i : Nat) (cs : List Layer) (t : EntryState) :=
  if t.need && decide (cppFirst i cs<i+cs.length) then [false,true] else [false]

theorem cpp_gives (o : Consecutive i cs) (t : EntryState) :
    cppGives i cs t=(if t.need && cs.any Layer.realHole then [false,true] else [false]) := by
  simp [cppGives,(cpp_first o).2.2.1]
#print axioms cpp_gives

theorem cpp_give (o : Consecutive i cs) (m : Mode f t cs) :
    don f t cs=f.toNat ∧ f.toNat*(cppFirst i cs-1)=f.toNat*firstFee cs := by
  cases f with
  | false => simp [don]
  | true =>
    obtain ⟨a,b⟩ := m rfl
    simp [don,a,b,(cpp_first o).2.2.2 b]
#print axioms cpp_give

def cppSum (cs : List Layer) :=
  cs.foldl (fun a r => a+r.realHole.toNat) 0

theorem cpp_sum (cs : List Layer) :
    cppSum cs=(cs.map fun r => r.realHole.toNat).sum := by
  suffices ∀ v : Nat, cs.foldl (fun a r => a+r.realHole.toNat) v=
      v+(cs.map fun r => r.realHole.toNat).sum by simpa [cppSum] using this 0
  induction cs with
  | nil => simp
  | cons r rs ih => intro v; simp [ih,Nat.add_assoc]
#print axioms cpp_sum

def cppBonus (i : Nat) (t : EntryState) : List Layer → Nat
  | [] => 0
  | r::_ => if i=1 ∧ t.need=true ∧ r.realHole=false then 1 else 0

theorem cpp_bonus (o : Consecutive i cs) (t : EntryState) :
    cppBonus i t cs=beginBonus t cs := by
  cases cs with
  | nil => rfl
  | cons r rs => simp [cppBonus,beginBonus,bonus,(consecutive_cons.mp o).1]
#print axioms cpp_bonus

def cppExit (i : Nat) (cs : List Layer) (t : EntryState) (f : Bool) : EntryState :=
  ⟨t.a-cs.length,t.l,
    t.b+cppSum cs+cppBonus i t cs-f.toNat-cs.length+min t.a cs.length,
    decide (0<t.need.toNat-f.toNat)⟩

theorem cpp_cast_sum (xs : List Layer) :
    ((xs.map fun r => r.realHole.toNat).sum : Nat) =
    ((xs.map fun r => (r.realHole.toNat:Int)).sum : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]
#print axioms cpp_cast_sum

theorem cpp_exit (pos : 0<i) (o : Consecutive i cs) (m : Mode f t cs) :
    cppExit i cs t f=(sweep f t cs).1 := by
  have h := sweep_exit f t pos o
  rw [(cpp_give o m).1] at h
  unfold cppExit
  rw [cpp_sum,cpp_bonus o]
  generalize (sweep f t cs).1=v at h ⊢
  rcases v with ⟨a,l,b,need⟩
  obtain ⟨ha,hl,hn,hb⟩ := h
  dsimp only at ha hl hn hb
  rw [← ha,← hl]
  rw [cpp_cast_sum,← hb]
  have e : decide (0<t.need.toNat-f.toNat)=need := by
    cases need <;> simp at hn ⊢ <;> omega
  rw [e]
#print axioms cpp_exit
end Scan
end P2775Temporal
