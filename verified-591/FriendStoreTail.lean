import FriendCppGrid
namespace P2775Temporal.Scan.Phys

def Defined (v : Mem) := ∀ i, i<9 → ∃ z, v i=some z
variable {v w : Mem} {j i n p k m : Nat} {x : Label}
theorem put_defined (h : Defined v) (i : Nat) (x : Label) : Defined (put v i x) := by
  intro a lt
  by_cases e : a=i
  · exact ⟨x,by simp [put,e]⟩
  · simpa [put,e] using h a lt
#print axioms put_defined

theorem shift_defined (h : Defined v) (run : shift v i n=some w) : Defined w := by
  induction n generalizing i w with
  | zero => rw [shift] at run; cases run; exact h
  | succ n ih =>
    rw [shift] at run
    cases e : shift v (i+1) n with
    | none => simp [e] at run
    | some u =>
      by_cases lt : i+1<9
      · obtain ⟨z,r⟩ := ih e i (by omega)
        simp [e,lt,r] at run
        subst w
        exact put_defined (ih e) _ _
      · simp [e,lt] at run
#print axioms shift_defined

theorem compact_defined {b : Nat} (h : Defined v)
    (run : compact k m x n i j v=some (w,b,p)) : Defined w := by
  induction n generalizing i j v w b p with
  | zero => rw [compact] at run; cases run; exact h
  | succ n ih =>
    rw [compact] at run
    split at run
    · rename_i lt
      obtain ⟨z,r⟩ := h i lt
      cases e : eraseBy k m x z with
      | true =>
        simp [r,e] at run
        exact ih h run
      | false =>
        by_cases j9 : j<9
        · cases u : compact k m x n (i+1) (j+1) (put v j z) with
          | none => simp [r,e,j9,u] at run
          | some triple =>
            obtain ⟨w',b',p'⟩ := triple
            simp [r,e,j9,u] at run
            rw [← run.1]
            exact ih (put_defined h j z) u
        · simp [r,e,j9] at run
    · contradiction
#print axioms compact_defined

theorem add_defined {r t : Row} (h : Defined r.v) (run : add r k x=some t) :
    Defined t.v := by
  unfold add at run
  cases a : seek r.v x.1 0 r.sz with
  | none => simp [a] at run
  | some y =>
    by_cases rej : rejectHit x y=true
    · simp [a,rej] at run; subst t; exact h
    cases c : seek r.v 2 0 r.sz with
    | none => simp [a,rej,c] at run
    | some z =>
      by_cases exp : expensive k (cppMin k x z) x=true
      · simp [a,rej,c,exp] at run; subst t; exact h
      cases d : compact k (cppMin k x z) x r.sz 0 0 r.v with
      | none => simp [a,rej,c,exp,d] at run
      | some triple =>
        obtain ⟨u,b,q⟩ := triple
        have ok := compact_defined h d
        by_cases good : b<9 ∧ q≤b
        · cases e : shift u q (b-q) with
          | none => simp [a,rej,c,exp,d,insertAt,good,e] at run
          | some mem =>
            simp [a,rej,c,exp,d,insertAt,good,e] at run
            subst t
            exact put_defined (shift_defined ok e) _ _
        · simp [a,rej,c,exp,d,insertAt,good] at run
#print axioms add_defined

theorem save_defined {K H size : Nat} {loc : Nat → Option Nat} {b c : Buf}
    {z : EntryState × Nat} {init : Label} (all : ∀ i, Defined (b i).v)
    (run : save (some init) K H loc size b z=some c) :
    ∀ i, Defined (c i).v := by
  let q := keyOf z.1
  let pos := loc (keyId K H q)
  let j := pos.getD size
  let r := if pos.isNone then emptyRow (some init) else b j
  have h : Defined r.v := by
    unfold r
    split
    · exact fun _ _ => ⟨init,rfl⟩
    · exact all _
  change (do let out ← add r q.1 (z.1.a,z.2); some (fun a => if a=j then out else b a))=some c at run
  cases e : add r q.1 (z.1.a,z.2) with
  | none => simp [e] at run
  | some t =>
    simp [e] at run
    subst c
    intro i
    dsimp only
    split
    · exact add_defined h e
    · exact all _
#print axioms save_defined

theorem initialized {K H : Nat} {b : Buf} {s : Store} {L : Calls} {init : Label}
    (h : Writes (some init) K H L s b) : ∀ i, Defined (b i).v := by
  induction h with
  | start => exact fun _ _ _ => ⟨init,rfl⟩
  | push _ _ step ih => exact save_defined ih step
#print axioms initialized

theorem candidate {K H : Nat} {L : Calls} (ok : Certified n K H L) :
    let s := L.foldl (storeAdd K H) blank
    ∃ b, Writes (some (0,0)) K H L s b ∧ (∀ i, Defined (b i).v) ∧
      emit b 0 s.keys=some (switchRow L) ∧ clearLoc K H s.loc s.keys=blank.loc := by
  obtain ⟨b,wr,_,em,cl⟩ := ok.2.2.2 (some (0,0))
  exact ⟨b,wr,initialized wr,em,cl⟩
#print axioms candidate
end P2775Temporal.Scan.Phys
