import FinalIntegrationRowSearch
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- snoc exposes shift's unwinding order, reading the updated memory.
inductive Slide (j : Nat) (start : Mem) : Nat → Mem → Prop where
  | stop : j<9 → Slide j start j start
  | snoc {i v z} : Slide j start (i+1) v → i+1≤j → Index (i+1:Nat) 9 →
      Index (((i+1:Nat):Int)-1) 9 → v i=some z → Slide j start i (put v (i+1) z)

theorem slide_steps {v w : Mem} {i n j : Nat} (room : j<9) (eq : i+n=j)
    (run : shift v i n=some w) : Slide j v i w := by
  induction n generalizing i w with
  | zero =>
    rw [Nat.add_zero] at eq
    cases run
    subst i
    exact .stop room
  | succ n ih =>
    have lt : i+1<9 := by omega
    cases step : shift v (i+1) n with
    | none => simp [Phys.shift,step] at run
    | some u =>
      cases rd : u i with
      | none => simp [Phys.shift,step,lt,rd] at run
      | some z =>
        simp [Phys.shift,step,lt,rd] at run
        subst w
        exact .snoc (ih (by omega) step) (by omega) (by unfold Index; omega)
          (by unfold Index; omega) rd
#print axioms slide_steps

def InsertChecked (v : Mem) (j p : Nat) (x : Label) (w : Mem) :=
  j<9 ∧ p≤j ∧ Index p 9 ∧ j+1≤9 ∧ ∃ u, Slide j v p u ∧ w=put u p x

theorem insert_checked {v w : Mem} {j p : Nat} {x : Label} (h : insertAt v j p x=some w) :
    InsertChecked v j p x w := by
  unfold insertAt at h
  split at h
  · rename_i e
    simp at e
    cases r : shift v p (j-p) with
    | none => simp [r] at h
    | some u =>
      exact ⟨e.1,e.2,by unfold Index; omega,by omega,u,slide_steps e.1 (by omega) r,
        by simpa [r] using h.symm⟩
  · contradiction
#print axioms insert_checked

def AddReads (r : Row) (k : Nat) (x : Label) (out : Option Row) :=
  r.sz≤9 ∧ k≤999 ∧ x.1≤k ∧ x.2≤infCost ∧
  ∃ pos first, SearchRead r.v x.1 r.sz 0 pos first ∧ Recheck r.v r.sz pos first ∧
    if rejectHit x first then out=some r else
    ∃ h hit, SearchRead r.v 2 r.sz 0 h hit ∧ Recheck r.v r.sz h hit ∧
      (∀ z, hit=some z → Machine ((k:Int)-z.1) ∧ (3≤k-z.1 → r.v h=some z)) ∧
      let m := cppMin k x hit
      m≤infCost ∧ MiddleTest k m x ∧
      if expensive k m x then out=some r else
      ∃ v j p w, compact k m x r.sz 0 0 r.v=some (v,j,p) ∧
        SweepRow k m x r.sz 0 0 0 r.v v j p ∧ InsertChecked v j p x w ∧
        out=some ⟨j+1,w⟩

theorem checked_add {r : Row} {k : Nat} {x : Label} {l : List Label}
    (rep : Rep r l) (ok : RowOK infCost k l) (k9 : k≤999) (valid : x.1≤k ∧ x.2≤infCost) :
    AddReads r k x (Phys.add r k x) := by
  have cap : r.sz≤9 := rep.1.symm ▸ ok.size
  obtain ⟨pos,read1,guard1,_,_⟩ := search_read rep.2 (by rw [Nat.zero_add,rep.1]) cap x.1
  refine ⟨cap,k9,valid.1,valid.2,pos,_,read1,guard1,?_⟩
  have a : seek r.v x.1 0 r.sz=some (firstAt l x.1) := by rw [rep.1,seek_ok _ rep.2]
  cases e : rejectHit x (firstAt l x.1) with
  | true => simp [Phys.add,a,e]
  | false =>
    simp only [Bool.false_eq_true,if_false]
    obtain ⟨h,read2,guard2,_,hit⟩ := search_read rep.2 (by rw [Nat.zero_add,rep.1]) cap 2
    let m := cppMin k x (firstAt l 2)
    have mc : m≤infCost := by
      have t := valid.2
      unfold m cppMin
      cases firstAt l 2 <;> dsimp only <;> repeat' first | omega | split
    refine ⟨h,_,read2,guard2,?_,mc,middle_test k9 mc valid,?_⟩
    · intro z ez
      have g := ok.bounds z (hit z ez)
      rw [ez] at guard2
      exact ⟨by unfold Machine; omega,fun _ => guard2.2.2⟩
    have b : seek r.v 2 0 r.sz=some (firstAt l 2) := by rw [rep.1,seek_ok _ rep.2]
    change (if expensive k m x then _ else _)
    cases d : expensive k m x with
    | true => simp [Phys.add,a,b,e,← show m=cppMin k x (firstAt l 2) from rfl,d]
    | false =>
      simp only [Bool.false_eq_true,if_false]
      have fail : rejected l x=false := by
        unfold rejected
        cases eq : firstAt l x.1 <;> rw [eq] at e <;> exact e
      have mi : m=threshold infCost k l x := min_ok _ _ _ valid.2
      have room : (survivors k m l x).length<9 := by
        rw [mi] at d ⊢
        exact (ok.insert valid (by simp [fail]) (by simp [d])).2
      obtain ⟨v,run,span,_⟩ := compact_ok (k:=k) (m:=m) (x:=x) rep.2 (Nat.le_refl _)
      rw [Nat.zero_add] at run
      obtain ⟨w,ins,_⟩ := insert_ok (x:=x) span (List.Pairwise.filter _ ok.order) room
      have sw := sweep_checked rep.2 (by rw [Nat.zero_add,rep.1]) cap (Nat.le_refl 0)
        (Nat.le_refl 0) k9 mc ok.bounds _ _ _ run
      rw [Nat.zero_add] at sw
      rw [← rep.1] at run
      refine ⟨v,_,_,w,run,sw,insert_checked ins,?_⟩
      unfold m at d run ins
      simp [Phys.add,a,b,e,d,run,ins,m]
#print axioms checked_add

end P2775Temporal.Scan.FinalIntegration
