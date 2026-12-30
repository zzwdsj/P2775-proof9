import FriendStoreCells
namespace P2775Temporal.Scan.Phys
variable {v : Mem} {i j k m : Nat} {x : Label} {L : List Label}

-- Reading or writing out of bounds, or reading an absent label, fails.
def compact (k m : Nat) (x : Label) : Nat → Nat → Nat → Mem → Option (Mem × Nat × Nat)
  | 0,_,j,v => some (v,j,0)
  | n+1,i,j,v => if i<9 then do
      let z ← v i
      if eraseBy k m x z then compact k m x n (i+1) j v
      else if j<9 then do
        let (w,b,p) ← compact k m x n (i+1) (j+1) (put v j z)
        some (w,b,p+(decide (z.1<x.1)).toNat)
      else none
    else none

theorem compact_ok (h : Span v i L) (le : j≤i) :
    let S := survivors k m L x
    ∃ w, compact k m x L.length i j v=some (w,j+S.length,(leftOf x S).length) ∧
      Span w j S ∧ ∀ a, a<j → w a=v a := by
  induction L generalizing i j v with
  | nil => exact ⟨v,rfl,trivial,fun _ _ => rfl⟩
  | cons z l ih =>
    rw [Span] at h
    have j9 : j<9 := Nat.lt_of_le_of_lt le h.1
    cases e : eraseBy k m x z with
    | true =>
      simpa [survivors,compact,h.1,h.2.1,e] using ih h.2.2 (Nat.le_succ_of_le le)
    | false =>
      have tail : Span (put v j z) (i+1) l :=
        span_congr h.2.2 (fun a b _ => by simp [put,show a≠j by omega])
      obtain ⟨w,run,ok,keep⟩ := ih tail (Nat.succ_le_succ le)
      have atj : w j=some z := by rw [keep j (by omega)]; simp [put]
      have below (a) (lt : a<j) : w a=v a := by
        rw [keep a (by omega)]; simp [put,Nat.ne_of_lt lt]
      have step : survivors k m (z::l) x=z::survivors k m l x := by simp [survivors,e]
      dsimp only
      rw [step]
      refine ⟨w,?_,⟨j9,atj,ok⟩,below⟩
      have eq : j+1+(survivors k m l x).length=j+((survivors k m l x).length+1) := by omega
      rw [eq] at run
      by_cases lt : z.1<x.1 <;> simp [compact,h.1,h.2.1,j9,e,run,lt,leftOf] at *
#print axioms compact_ok
end P2775Temporal.Scan.Phys
