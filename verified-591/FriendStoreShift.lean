import FriendStoreCompact
namespace P2775Temporal.Scan.Phys
variable {v : Mem} {i : Nat} {x : Label} {L : List Label}

-- Unwind in descending order: i+n to i+n+1, ... , i to i+1.
def shift (v : Mem) : Nat → Nat → Option Mem
  | _,0 => some v
  | i,n+1 => do
    let w ← shift v (i+1) n
    if i+1<9 then do
      let z ← w i
      some (put w (i+1) z)
    else none

theorem shift_ok (h : Span v i L) (room : i+L.length<9) :
    ∃ w, shift v i L.length=some w ∧ Span w (i+1) L ∧ ∀ a, a≤i → w a=v a := by
  induction L generalizing i with
  | nil => exact ⟨v,rfl,trivial,fun _ _ => rfl⟩
  | cons z l ih =>
    rw [Span] at h
    rw [List.length_cons] at room
    have lt : i+1<9 := by omega
    obtain ⟨w,e,same,pre⟩ := ih h.2.2 (by omega)
    have read := (pre i (by omega)).trans h.2.1
    refine ⟨put w (i+1) z,by simp [shift,e,lt,read],?_,?_⟩
    · rw [Span]
      exact ⟨lt,by simp [put],span_congr same
        (fun a b _ => by simp [put,show a≠i+1 by omega])⟩
    · intro a b
      simp [put,show a≠i+1 by omega,pre a (by omega)]
#print axioms shift_ok

def insertAt (v : Mem) (j p : Nat) (x : Label) : Option Mem :=
  if j<9 && p≤j then do
    let w ← shift v p (j-p)
    some (put w p x)
  else none

theorem insert_ok (h : Span v 0 L) (ord : Rising L) (room : L.length<9) :
    ∃ w, insertAt v L.length (leftOf x L).length x=some w ∧ Span w 0 (place L x) := by
  let A := leftOf x L
  let B := rightOf x L
  have eq : A++B=L := partition ord
  have len := congrArg List.length eq
  rw [List.length_append] at len
  have sp : Span v 0 (A++B) := eq.symm ▸ h
  obtain ⟨sa,sb⟩ := span_append.mp sp
  rw [Nat.zero_add] at sb
  obtain ⟨w,run,tail,keep⟩ := shift_ok sb (by omega)
  refine ⟨put w A.length x,?_,?_⟩
  · change insertAt v L.length A.length x=_
    simp [insertAt,room,show A.length≤L.length by omega,show L.length-A.length=B.length by omega,run]
  · change Span _ 0 (A++x::B)
    rw [span_append,Nat.zero_add,Span]
    refine ⟨span_congr sa ?_,by omega,by simp [put],span_congr tail ?_⟩
    · intro a _ ha
      simp [put,show a≠A.length by omega,keep a (by omega)]
    · intro a ha _
      simp [put,show a≠A.length by omega]
#print axioms insert_ok
end P2775Temporal.Scan.Phys
