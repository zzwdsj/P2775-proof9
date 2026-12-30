import FinalIntegrationResult
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def follows (s : Option LiveRows) (q : TraceFinal.Run (Option LiveRows)) :=
  ∀ t, q.2=some t → ∃ r, s=some r ∧
    ∀ u v, replayCapacity q.1 (atRows u v r)=atRows u v t

def transparentLog (l : Log) := ∀ c, replayCapacity l c=c

theorem prepend {s : Option LiveRows} {q : TraceFinal.Run (Option LiveRows)}
    {l : Log} (h : transparentLog l) (e : follows s q) : follows s (pre l q) := by
  intro t m
  obtain ⟨r,w,v⟩ := e t m
  exact ⟨r,w,fun a b => by rw [pre,capacity_append,h]; exact v a b⟩
#print axioms prepend

theorem compose {s : Option LiveRows} {q z : TraceFinal.Run (Option LiveRows)}
    (h : follows s q) (e : follows q.2 z) : follows s (pre q.1 z) := by
  intro t m
  obtain ⟨r,w,v⟩ := e t m
  obtain ⟨r',w',v'⟩ := h r w
  exact ⟨r',w',fun a b => by rw [pre,capacity_append,v',v]⟩
#print axioms compose

theorem skipped (s : Option LiveRows) {l : Log} (h : transparentLog l) : follows s (l,s) :=
  fun t m => ⟨t,m,fun _ _ => h _⟩
#print axioms skipped

def maybeSave (a : ForwardTables) (init : Option Label) (K H j B : Nat) (x : Item) :
    Option LiveRows → TraceFinal.Run (Option LiveRows)
  | none => ([],none)
  | some r => TraceFinal.save a init K H j B r x

theorem one_save (a : ForwardTables) (init : Option Label) (K H j B : Nat) (x : Item)
    (s : Option LiveRows) : follows s (maybeSave a init K H j B x s) := by
  cases s with
  | none => exact skipped none (l:=[]) (fun _ => rfl)
  | some r => exact fun t h => ⟨r,rfl,save_cap h⟩
#print axioms one_save

def clean : TraceFinal.Instr → Bool
  | .note (.vector ..) => false
  | _ => true

theorem interpret_cap (a : ForwardTables) (init : Option Label) (K H j B : Nat) (c : Code)
    (s : Option LiveRows) (h : c.all clean=true) : follows s (interpret a init K H j B c s) := by
  induction c generalizing s with
  | nil => exact skipped s (l:=[]) (fun _ => rfl)
  | cons e c ih =>
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp h
    cases e with
    | note e =>
      rw [interpret]
      apply prepend _ (ih s tail)
      intro v
      cases e <;> first | rfl | contradiction
    | store x =>
      rw [interpret.eq_def]
      exact compose (one_save a init K H j B x s) (ih _ tail)
#print axioms interpret_cap

theorem clean_loop {α : Type} (tag : String) (f : α → TraceFinal.Run Bool) (body : α → Code)
    (xs : List α) (ok : ∀ x, (notes (f x).1).all clean=true) (h : ∀ x, (body x).all clean=true) :
    (loop tag f body xs).all clean=true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [loop]
    have e : (notes (.test tag true::(f x).1)).all clean=true :=
      Bool.and_eq_true_iff.mpr ⟨rfl,ok x⟩
    split <;> simp only [List.all_append,e,h,ih,List.all_nil,Bool.and_true]
#print axioms clean_loop

theorem station_clean (r : Layer) (T H : Nat) (L : Calls) :
    (stationCode r T H L).all clean=true := by
  have all {α : Type} (l : List α) (f : α → Code) (h : ∀ x, (f x).all clean=true) :
      (l.flatMap f).all clean=true := by
    induction l <;> simp_all only [List.flatMap_nil,List.flatMap_cons,List.all_append,List.all_nil,Bool.and_true]
  have app (l t : Code) (h : l.all clean=true) (e : t.all clean=true) : (l++t).all clean=true := by
    rw [List.all_append,h,e]; rfl
  unfold stationCode
  apply all
  rintro ⟨t,v⟩
  apply app _ _ rfl
  apply all
  intro d
  apply app _ _ rfl
  split
  · rfl
  apply app _ _ rfl
  apply all
  intro s
  apply all
  intro x
  apply app _ _ rfl
  apply clean_loop _ _ _ _ (fun _ => rfl)
  intro y
  apply app _ _ _ rfl
  apply app _ _ rfl
  apply all
  intro m
  rfl
#print axioms station_clean

theorem ys_cap (a : ForwardTables) (init : Option Label) (K H j B y : Nat)
    (xs : Calls) (s : Option LiveRows) : follows s (ys a init K H j B y xs s) := by
  induction xs generalizing s y with
  | nil => exact skipped s (l:=[.test "y<=lim" false]) (fun _ => rfl)
  | cons x xs ih =>
    rw [ys.eq_def]
    dsimp only
    let e : Log := [.test "y<=lim" true,.calc "val" [y,(y:Int)-1,(y:Int)*(y-1:Int),
      y*(y-1)/2,x.2]] ++ (gate a j B x).1
    have h : transparentLog e := by
      intro c; unfold e gate; split <;> rfl
    split
    · have q := prepend h (compose (one_save a init K H j B x s)
        (ih (y+1) (maybeSave a init K H j B x s).2))
      cases s <;> simp only [pre,maybeSave,List.append_assoc,e] at q ⊢ <;> exact q
    · exact skipped s h
#print axioms ys_cap
end P2775Temporal.Scan.FinalIntegration
