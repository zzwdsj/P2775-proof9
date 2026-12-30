import RushFrontSafeScan
namespace P2775Temporal.Scan.FinalIntegration.RushFrontSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {n K H i j B C : Nat} {rs cs : List Layer} {raw L : Calls}

-- The old source of every survivor is still readable when its turn arrives.
theorem sweep_values {k m sz p b q : Nat} {x : Label} {v w : Mem}
    (s : SweepRow k m x sz i j p v w b q) :
    j≤b ∧ (∀ t, t<j ∨ b≤t → w t=v t) ∧
    ∀ t, j≤t → t<b → ∃ h z, i≤h ∧ h<sz ∧ v h=some z ∧
      eraseBy k m x z=false ∧ w t=some z := by
  induction s with
  | done => exact ⟨Nat.le_refl _,fun _ _ => rfl,by intros; omega⟩
  | skip _ _ _ _ _ _ _ _ _ ih =>
    refine ⟨ih.1,ih.2.1,?_⟩
    intro t l u
    obtain ⟨h,z,e,r⟩ := ih.2.2 t l u
    exact ⟨h,z,by omega,r⟩
  | @keep i j p v z w b q pj ji lt ix rd test ok _ _ _ _ _ ih =>
    obtain ⟨le,keep,orig⟩ := ih
    refine ⟨by omega,?_,?_⟩
    · intro t h
      rw [keep t (by omega)]
      simp [put,show t≠j by omega]
    · intro t l u
      by_cases e : t=j
      · subst t
        exact ⟨i,z,Nat.le_refl _,lt,rd,ok,by rw [keep _ (by omega)]; simp [put]⟩
      obtain ⟨h,y,lo,hi,atH,yes,eq⟩ := orig t (by omega) u
      simp [put,show h≠j by omega] at atH
      exact ⟨h,y,by omega,hi,atH,yes,eq⟩
#print axioms sweep_values

theorem slide_values {v w : Mem} (s : Slide j v i w) :
    ∀ t, w t=if i<t ∧ t≤j then v (t-1) else v t := by
  induction s with
  | stop => intro t; rw [if_neg (by omega)]
  | @snoc i u z _ le _ _ rd ih =>
    intro t
    have r := ih i
    rw [if_neg (by omega)] at r
    by_cases e : t=i+1
    · subst t
      simp [put,le,← r,rd]
    · rw [put,if_neg e,ih]
      split <;> split <;> first | rfl | omega
#print axioms slide_values

def SlotUpdate (r : Row) (k : Nat) (x : Label) (u : Row) :=
  Defined u.v ∧ u.sz≤9 ∧ (∀ t, u.sz≤t → u.v t=r.v t) ∧
  (u=r ∨ ∃ m v j p, SweepRow k m x r.sz 0 0 0 r.v v j p ∧
    p≤j ∧ u.sz=j+1 ∧
    (∀ t, u.v t=if t=p then some x else if p<t ∧ t≤j then v (t-1) else v t) ∧
    (∀ t, t<j → ∃ h z, h<r.sz ∧ r.v h=some z ∧ eraseBy k m x z=false ∧ v t=some z))

theorem slot_update {r u : Row} {k : Nat} {x : Label} (d : Defined r.v)
    (a : AddReads r k x (some u)) : SlotUpdate r k x u := by
  obtain ⟨cap,_,_,_,_,_,_,_,a⟩ := a
  split at a
  · cases a; exact ⟨d,cap,fun _ _ => rfl,Or.inl rfl⟩
  obtain ⟨_,_,_,_,_,_,_,a⟩ := a
  split at a
  · cases a; exact ⟨d,cap,fun _ _ => rfl,Or.inl rfl⟩
  obtain ⟨v,j,p,w,run,sweep,⟨room,le,_,size,t,slide,eq⟩,out⟩ := a
  cases out
  subst w
  have h := sweep_values sweep
  have dt : Defined t := by
    intro i hi
    rw [slide_values slide]
    split <;> exact compact_defined d run _ (by omega)
  refine ⟨put_defined dt _ _,size,?_,Or.inr ⟨_,_,_,_,sweep,le,rfl,?_,?_⟩⟩
  · intro i hi
    change j+1≤i at hi
    change put t p x i=_
    rw [put,if_neg (by omega),slide_values slide,if_neg (by omega),h.2.1 _ (by omega)]
  · intro i
    change put t p x i=_
    rw [put,slide_values slide]
  · intro i hi
    obtain ⟨b,z,_,r⟩ := h.2.2 i (Nat.zero_le _) hi
    exact ⟨b,z,r⟩
#print axioms slot_update

-- Rebuild both fields of each label. Outside the nine-element array the
-- mathematical function is left unchanged so the result can replace a Buf row.
def copyRow (r : Row) : Row :=
  ⟨r.sz,fun t => if t<9 then (r.v t).map (fun z => (z.1,z.2)) else r.v t⟩

theorem copy_row (r : Row) : copyRow r=r := by
  have e : (fun t => if t<9 then (r.v t).map (fun z => (z.1,z.2)) else r.v t)=r.v := by
    funext t
    cases r.v t <;> simp
  exact congrArg (Row.mk r.sz) e
#print axioms copy_row

def moveRows (b : Buf) (size : Nat) : Buf := fun i => if i<size then copyRow (b i) else b i

theorem move_rows (b : Buf) (size : Nat) : moveRows b size=b := by
  funext t; simp [moveRows,copy_row]
#print axioms move_rows

def copyItem (x : Item) : Item :=
  (⟨x.1.a,x.1.l,x.1.b,x.1.need⟩,x.2)

theorem move_cur (l : Calls) : l.map copyItem=l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,ih]; rfl
#print axioms move_cur

end P2775Temporal.Scan.FinalIntegration.RushFrontSafe
