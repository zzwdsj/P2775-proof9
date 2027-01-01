import FriendStoreDrain
import FriendInt
namespace P2775Temporal.Scan.Phys
-- size, capacity, total live elements relocated by a doubling implementation.
structure Vec where
  size : Nat
  cap : Nat
  moved : Nat

def Vec.push (s : Vec) : Vec :=
  if s.size<s.cap then ⟨s.size+1,s.cap,s.moved⟩
  else ⟨s.size+1,max 1 (2*s.cap),s.moved+s.size⟩
def Vec.batch (s : Vec) : Nat → Vec
  | 0 => s
  | n+1 => (s.batch n).push

theorem grow (s : Vec) (n : Nat) (ok : s.size≤s.cap) :
    let r := s.batch n
    r.size=s.size+n ∧ r.size≤r.cap ∧ r.cap≤max s.cap (2*(s.size+n)) ∧
      r.moved+s.cap≤s.moved+r.cap := by
  induction n with
  | zero => simp [Vec.batch,ok]; omega
  | succ n ih =>
    dsimp only at ih
    simp only [Vec.batch,Vec.push]
    split <;> simp only <;> omega
#print axioms grow

-- cur.clear() before reserve: no live relocations in the reserve itself.
theorem clear_reserve (oldCap rows count bound : Nat) (old : oldCap≤2*bound)
    (a : rows≤bound) (b : count≤bound) :
    let r := (Vec.mk 0 (max oldCap rows) 0).batch count
    r.size=count ∧ r.cap≤2*bound ∧ r.moved≤2*count := by
  have := grow ⟨0,max oldCap rows,0⟩ count (Nat.zero_le _)
  dsimp only at *
  omega
#print axioms clear_reserve

-- Relocation need only preserve initialized live fields. No condition on the tail.
def Copied (n : Nat) (b c : Buf) :=
  ∀ j, j<n → (c j).sz=(b j).sz ∧ ∀ i, i<(b j).sz → (c j).v i=(b j).v i

theorem relocate {n : Nat} {b c : Buf} (copy : Copied n b c) (j : Nat) (lt : j<n)
    (l : List Label) (rep : Rep (b j) l) : Rep (c j) l := by
  obtain ⟨sz,eq⟩ := copy j lt
  refine ⟨sz.trans rep.1,span_congr rep.2 ?_⟩
  intro i _ h
  exact eq i (by rw [rep.1]; omega)
#print axioms relocate

theorem slot_limits {j p : Nat} (room : j<9) (pos : p≤j) :
    p<9 ∧ fits32 (j+1:Int) ∧ ∀ i : Nat, p<i → i≤j → i<9 ∧ i-1<j ∧ fits32 (i-1:Int) := by
  unfold fits32
  refine ⟨by omega,by omega,?_⟩
  intro i h hi; omega
#print axioms slot_limits
end P2775Temporal.Scan.Phys
