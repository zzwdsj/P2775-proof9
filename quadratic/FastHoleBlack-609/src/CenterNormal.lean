import LoanRotation
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable (d : RearSpan T y s h A)
    (parks : ValidParks T.cutTree (ascent T y) (T.dep y) 0 P)

def Centered (T : RootedTree) (y h : Nat) (P : List ParkEntry) (L : List Wire) :=
  ∀ i, 0<i → i≤h → Own (ascent T y i)∈L ∨ (i=2 ∧ Loan P L (ascent T y i))

include d parks in
theorem RearSpan.centered (g : Routing T y P A L) :
    ∃ M, Routing T y P A M ∧ travel T M ≤ travel T L ∧ Centered T y h P M := by
  obtain ⟨M,a,le,norm⟩ := d.normalize parks g (Nat.le_refl h)
  by_cases ok : Centered T y h P M
  · exact ⟨M,a,le,ok⟩
  unfold Centered at ok
  simp only [Classical.not_forall,not_or] at ok
  obtain ⟨i,lo,hi,no,exc⟩ := ok
  have loan := (norm i lo hi).resolve_left no
  have ne : i≠2 := fun e => exc ⟨e,loan⟩
  obtain ⟨q,z,mq,mz,p⟩ := loan
  have ci := d.center (P:=P) lo hi
  obtain ⟨aq,zero,stop,lt⟩ := d.rear_release parks (x:=q) (v:=ascent T y i)
    (a.send _ mq) (by omega)
  have two : 2≤h := by omega
  have c1 := d.center (P:=P) (by decide) two
  have diff : ascent T y i≠ascent T y 2 := by
    intro e
    have p1 := ci.2.1
    rw [e,c1.2.1] at p1
    omega
  have old : Loan P M (ascent T y i) := ⟨q,z,mq,mz,p⟩
  have own := (norm 2 (by decide) two).resolve_right fun loan2 =>
    diff (loan_unique parks a old loan2)
  have can : CanSend T y P A (true,q) (ascent T y 2) :=
    ⟨.inl ⟨aq,by change ¬0<level T y q; omega⟩,1,stop,by change level T y q<1; omega,
      by change 1<level T y (ascent T y 2); omega⟩
  obtain ⟨N,b,fee,fix,mq',mz',pres⟩ := a.rotate mq mz own diff
    ⟨ci.2.2,by change 0<level T y (ascent T y i); omega⟩ can
    (by rw [d.loan_price parks p (by decide) two zero,d.loan_price parks p (by omega) hi zero]; omega)
  refine ⟨N,b,Nat.le_trans fee le,?_⟩
  intro j lj hj
  by_cases e : j=2
  · subst j
    exact .inr ⟨rfl,q,z,mq',mz',p⟩
  left
  have nj : ascent T y j≠ascent T y 2 := by
    intro f
    have eq := (d.center (P:=P) lj hj).2.1
    rw [f,c1.2.1] at eq
    omega
  rcases norm j lj hj with self|loan
  · exact pres _ nj self
  · rw [loan_unique parks a loan old]
    exact fix

include d parks in
theorem RearSpan.exact_centered :
    ExactRoute T.cutTree (ascent T y) (T.dep y) P A k ↔
      ∃ L, Routing T y P A L ∧ Centered T y h P L ∧ travel T L ≤ k := by
  rw [exact_tagged]
  constructor
  · rintro ⟨L,g,le⟩
    obtain ⟨M,b,fee,c⟩ := d.centered parks g
    exact ⟨M,b,c,Nat.le_trans fee le⟩
  · exact fun ⟨L,g,_,le⟩ => ⟨L,g,le⟩

theorem NetEntry.exact_centered {l H} (e : NetEntry T s A l y H n) (ne : y≠s)
    (pk : ValidParks T.cutTree (ascent T y) (T.dep y) 0 P) :
    ExactRoute T.cutTree (ascent T y) (T.dep y) P H k ↔
    ∃ h L, RearSpan T y s h H ∧ Routing T y P H L ∧ Centered T y h P L ∧ travel T L ≤ k := by
  obtain ⟨h,sp⟩ := e.span ne
  constructor
  · intro route
    obtain ⟨L,g,c,f⟩ := (sp.exact_centered pk).mp route
    exact ⟨h,L,sp,g,c,f⟩
  · rintro ⟨_,L,_,g,_,f⟩
    exact exact_tagged.mpr ⟨L,g,f⟩

-- CHECKPOINT NetEntry.exact_centered 双向等价，唯一例外严格限定 i=2 即 c₁。该例外两弧费为 λY+3。
#print axioms RearSpan.centered
#print axioms NetEntry.exact_centered
end P2775Temporal
