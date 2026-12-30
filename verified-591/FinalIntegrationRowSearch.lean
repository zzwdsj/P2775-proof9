import FinalIntegrationKeyDebit
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- The second guard reads the same hit again, or short circuits at sz.
inductive SearchRead (v : Mem) (key sz : Nat) : Nat → Nat → Option Label → Prop where
  | endAt : sz≤9 → SearchRead v key sz sz sz none
  | hit {i z} : i<sz → Index i 9 → v i=some z → key≤z.1 →
      SearchRead v key sz i i (some z)
  | next {i z p hit} : i<sz → Index i 9 → v i=some z → z.1<key → i+1≤sz →
      SearchRead v key sz (i+1) p hit → SearchRead v key sz i p hit

def Recheck (v : Mem) (sz p : Nat) (r : Option Label) :=
  match r with
  | none => p=sz
  | some z => p<sz ∧ Index p 9 ∧ v p=some z

theorem search_read {v : Mem} {i sz : Nat} {l : List Label}
    (h : Span v i l) (endPos : i+l.length=sz) (cap : sz≤9) (key : Nat) :
    ∃ p, SearchRead v key sz i p (firstAt l key) ∧ Recheck v sz p (firstAt l key) ∧
      p≤sz ∧ (∀ z, firstAt l key=some z → z∈l) := by
  induction l generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at endPos
    subst i
    exact ⟨_,.endAt cap,rfl,Nat.le_refl _,by simp [firstAt]⟩
  | cons z zs ih =>
    rw [Span] at h
    rw [List.length_cons] at endPos
    have idx : Index i 9 := by unfold Index; omega
    by_cases e : z.1<key
    · obtain ⟨p,w,r,b,m⟩ := ih h.2.2 (by omega)
      have t : firstAt (z::zs) key=firstAt zs key := by simp [firstAt,e,show ¬key≤z.1 by omega]
      rw [t]
      exact ⟨_,.next (by omega) idx h.2.1 e (by omega) w,r,b,fun y a => .tail _ (m y a)⟩
    · have t : firstAt (z::zs) key=some z := by simp [firstAt,e,show key≤z.1 by omega]
      rw [t]
      exact ⟨i,.hit (by omega) idx h.2.1 (by omega),⟨by omega,idx,h.2.1⟩,by omega,
        fun y a => (Option.some.inj a) ▸ List.Mem.head _⟩
#print axioms search_read

-- Each test records only the arithmetic and reads taken by short circuiting.
def MiddleTest (k m : Nat) (z : Label) :=
  z.1≤k ∧ z.2≤infCost ∧ (2≤z.1 → Machine ((k:Int)-z.1) ∧
    (3≤k-z.1 → Machine ((m:Int)+4)))

def CompactTest (k m : Nat) (x z : Label) :=
  (¬(z.1≤x.1 ∧ x.2≤z.2) → MiddleTest k m z) ∧
  (eraseBy k m x z=true ↔ z.1≤x.1 ∧ x.2≤z.2 ∨ 2≤z.1 ∧ 3≤k-z.1 ∧ m+4≤z.2)

theorem middle_test {k m : Nat} {z : Label} (k9 : k≤999) (m9 : m≤infCost)
    (ok : z.1≤k ∧ z.2≤infCost) : MiddleTest k m z := by
  have r := Phys.row_indices (sz:=0) (pos:=0) (h:=0) (i:=0) (j:=0) (p:=0)
    (a:=z.1) (v:=z.2) (by decide) (by decide) ⟨ok.1,k9,ok.2,m9⟩
  exact ⟨ok.1,ok.2,fun _ => ⟨r.2.2.2.1,fun _ => r.2.2.2.2.1⟩⟩
#print axioms middle_test

-- Unlike compact's return accumulator, p is the live forward cursor p2.
inductive SweepRow (k m : Nat) (x : Label) (sz : Nat) :
    Nat → Nat → Nat → Mem → Mem → Nat → Nat → Prop where
  | done {j p v} : p≤j → j≤sz → sz≤9 → SweepRow k m x sz sz j p v v j p
  | skip {i j p v z w b q} : p≤j → j≤i → i<sz → Index i 9 → v i=some z →
      CompactTest k m x z → eraseBy k m x z=true → i+1≤sz →
      SweepRow k m x sz (i+1) j p v w b q → SweepRow k m x sz i j p v w b q
  | keep {i j p v z w b q} : p≤j → j≤i → i<sz → Index i 9 → v i=some z →
      CompactTest k m x z → eraseBy k m x z=false → Index j 9 →
      p+(decide (z.1<x.1)).toNat≤j+1 → j+1≤i+1 → i+1≤sz →
      SweepRow k m x sz (i+1) (j+1) (p+(decide (z.1<x.1)).toNat) (put v j z) w b q →
      SweepRow k m x sz i j p v w b q

theorem sweep_checked {k m sz i j p : Nat} {x : Label} {v : Mem} {l : List Label}
    (span : Span v i l) (endPos : i+l.length=sz) (cap : sz≤9) (pj : p≤j) (ji : j≤i)
    (k9 : k≤999) (m9 : m≤infCost) (bounds : ∀ z∈l, z.1≤k ∧ z.2≤infCost) :
    ∀ w b q, compact k m x l.length i j v=some (w,b,q) →
      SweepRow k m x sz i j p v w b (p+q) := by
  induction l generalizing i j p v with
  | nil =>
    intro w b q run
    simp only [List.length_nil,Nat.add_zero] at endPos
    subst i
    cases run
    exact .done pj ji cap
  | cons z zs ih =>
    intro w b q run
    rw [Span] at span
    rw [List.length_cons] at endPos run
    have test : CompactTest k m x z :=
      ⟨fun _ => middle_test k9 m9 (bounds z (.head _)),by simp [eraseBy,expensive]⟩
    have tail := fun y h => bounds y (List.mem_cons_of_mem z h)
    have idx : Index i 9 := by unfold Index; omega
    have ltd : j<9 := by omega
    cases e : eraseBy k m x z with
    | true =>
      refine .skip pj ji (by omega) idx span.2.1 test e (by omega)
        (ih span.2.2 (by omega) pj (by omega) tail _ _ _ ?_)
      simpa [compact,span.1,span.2.1,e] using run
    | false =>
      have back : Span (put v j z) (i+1) zs :=
        span_congr span.2.2 (fun a h _ => by simp [put,show a≠j by omega])
      have plus : p+(decide (z.1<x.1)).toNat≤j+1 := by cases decide (z.1<x.1) <;> simp <;> omega
      cases step : compact k m x zs.length (i+1) (j+1) (put v j z) with
      | none => simp [compact,span.1,span.2.1,e,ltd,step] at run
      | some t =>
        obtain ⟨u,c,d⟩ := t
        simp [compact,span.1,span.2.1,e,ltd,step] at run
        obtain ⟨rfl,rfl,rfl⟩ := run
        refine .keep pj ji (by omega) idx span.2.1 test e (by unfold Index; omega)
          plus (by omega) (by omega) ?_
        rw [show p+(d+(decide (z.1<x.1)).toNat)=p+(decide (z.1<x.1)).toNat+d by omega]
        exact ih back (by omega) plus (by omega) tail _ _ _ step
#print axioms sweep_checked

end P2775Temporal.Scan.FinalIntegration
