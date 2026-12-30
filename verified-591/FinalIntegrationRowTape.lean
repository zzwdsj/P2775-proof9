import FinalIntegrationNeutral
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem push_join (f : VecOp → Change) (i k m : Nat) :
    pushes f i (k+m)=pushes f i k++pushes f (i+k) m := by
  induction k generalizing i with
  | zero => simp [pushes]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [pushes,List.range'_succ,List.map_cons,List.cons_append]
    have h := ih (i+1)
    rw [show i+Nat.succ k=i+1+k by omega]
    exact congrArg (List.cons _) h
#print axioms push_join

def orderedRows (s : Option LiveRows) (q : TraceFinal.Run (Option LiveRows)) :=
  ∀ t, q.2=some t → ∃ r, s=some r ∧
    pushes .row 0 r.keys.length ++ tape q.1=pushes .row 0 t.keys.length

theorem pre_rows {s : Option LiveRows} {q : TraceFinal.Run (Option LiveRows)}
    {l : Log} (h : tape l=[]) (e : orderedRows s q) : orderedRows s (pre l q) := by
  intro t m
  unfold tape at h
  obtain ⟨r,w,v⟩ := e t m
  exact ⟨r,w,by rw [pre,tape,strip_app,h,List.nil_append]; exact v⟩
#print axioms pre_rows

theorem join_rows {s : Option LiveRows} {q z : TraceFinal.Run (Option LiveRows)}
    (h : orderedRows s q) (e : orderedRows q.2 z) : orderedRows s (pre q.1 z) := by
  intro t m
  obtain ⟨r,w,v⟩ := e t m
  obtain ⟨r',w',v'⟩ := h r w
  exact ⟨r',w',by rw [pre,tape,strip_app,← List.append_assoc,v']; exact v⟩
#print axioms join_rows

theorem skip_rows (s : Option LiveRows) {l : Log} (h : tape l=[]) : orderedRows s (l,s) :=
  fun t m => ⟨t,m,by rw [h,List.append_nil]⟩
#print axioms skip_rows

theorem single_rows (a : ForwardTables) (init : Option Label) (K H j B : Nat) (x : Item)
    (s : Option LiveRows) : orderedRows s (maybeSave a init K H j B x s) := by
  cases s with
  | none => exact skip_rows none (l:=[]) rfl
  | some r =>
    intro t h
    refine ⟨r,rfl,?_⟩
    simp only [maybeSave,TraceFinal.save,pre,tape,strip_app,strip_cons,event,gate_tape,
      List.nil_append] at h ⊢
    split at h <;> rename_i g
    · rw [if_pos g]
      simp only [TraceFinal.push,directPush,cppPost] at h ⊢
      cases e : r.loc (keyId K H (keyOf x.1)) with
      | none =>
        simp only [e,Option.bind_eq_bind] at h ⊢
        cases z : Phys.add (emptyRow init) (keyOf x.1).1 (x.1.a,(cppPost x).2) with
        | none => simp [cppPost] at z; simp [z] at h
        | some b =>
          simp only [cppPost] at z
          simp only [z,Option.some_bind,Option.some.injEq] at h
          subst t
          simp only [List.length_append,List.length_cons,List.length_nil,push_join,Nat.zero_add]
          rfl
      | some k =>
        simp only [e,Option.bind_eq_bind] at h ⊢
        cases z : Phys.add (r.buf k) (keyOf x.1).1 (x.1.a,(cppPost x).2) with
        | none => simp [cppPost] at z; simp [z] at h
        | some b =>
          simp only [cppPost] at z
          simp only [z,Option.some_bind,Option.some.injEq] at h
          subst t; exact List.append_nil _
    · rw [if_neg g,Option.some.inj h]; exact List.append_nil _
#print axioms single_rows

theorem interpret_rows (a : ForwardTables) (init : Option Label) (K H j B : Nat) (c : Code)
    (s : Option LiveRows) (h : c.all clean=true) : orderedRows s (interpret a init K H j B c s) := by
  induction c generalizing s with
  | nil => exact skip_rows s (l:=[]) rfl
  | cons e c ih =>
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp h
    cases e with
    | note e =>
      rw [interpret]
      apply pre_rows _ (ih s tail)
      cases e <;> first | rfl | contradiction
    | store x =>
      rw [interpret.eq_def]
      exact join_rows (single_rows a init K H j B x s) (ih _ tail)
#print axioms interpret_rows

theorem ys_rows (a : ForwardTables) (init : Option Label) (K H j B y : Nat)
    (xs : Calls) (s : Option LiveRows) : orderedRows s (ys a init K H j B y xs s) := by
  induction xs generalizing s y with
  | nil => exact skip_rows s (l:=[.test "y<=lim" false]) rfl
  | cons x xs ih =>
    rw [ys.eq_def]
    dsimp only
    let e : Log := [.test "y<=lim" true,.calc "val" [y,(y:Int)-1,(y:Int)*(y-1:Int),
      y*(y-1)/2,x.2]] ++ (gate a j B x).1
    have h : tape e=[] := by
      unfold e gate; split <;> rfl
    split
    · have q := pre_rows h (join_rows (single_rows a init K H j B x s)
        (ih (y+1) (maybeSave a init K H j B x s).2))
      cases s <;> simp only [pre,maybeSave,List.append_assoc,e] at q ⊢ <;> exact q
    · exact skip_rows s h
#print axioms ys_rows
end P2775Temporal.Scan.FinalIntegration
