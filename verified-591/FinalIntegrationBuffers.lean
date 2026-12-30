import FinalIntegrationSegments
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {K H j B : Nat} {init : Option Label} {s t : LiveRows} {x : Item}

def atRows (cur rows : Vec) (r : LiveRows) : TraceFinal.Caps :=
  ⟨cur,rows.batch r.keys.length⟩

theorem push_cap (h : (TraceFinal.push init K H s x).2=some t) (cur rows : Vec) :
    replayCapacity (TraceFinal.push init K H s x).1 (atRows cur rows s)=atRows cur rows t := by
  simp only [TraceFinal.push,directPush,cppPost] at h ⊢
  cases e : s.loc (keyId K H (keyOf x.1)) with
  | none =>
    simp only [e,Option.bind_eq_bind] at h ⊢
    cases z : Phys.add (emptyRow init) (keyOf x.1).1 (x.1.a,(cppPost x).2) with
    | none => simp [cppPost] at z; simp [z] at h
    | some r =>
      simp only [cppPost] at z
      simp only [z,Option.some_bind,Option.some.injEq] at h
      subst t
      simp only [atRows,List.length_append,List.length_cons,List.length_nil]
      rfl
  | some k =>
    simp only [e,Option.bind_eq_bind] at h ⊢
    cases z : Phys.add (s.buf k) (keyOf x.1).1 (x.1.a,(cppPost x).2) with
    | none => simp [cppPost] at z; simp [z] at h
    | some r =>
      simp only [cppPost] at z
      simp only [z,Option.some_bind,Option.some.injEq] at h
      subst t
      rfl
#print axioms push_cap

theorem save_cap (h : (TraceFinal.save a init K H j B s x).2=some t) (cur rows : Vec) :
    replayCapacity (TraceFinal.save a init K H j B s x).1 (atRows cur rows s)=atRows cur rows t := by
  have g (c : TraceFinal.Caps) : replayCapacity (gate a j B x).1 c=c := by
    unfold gate
    split <;> rfl
  simp only [TraceFinal.save,pre] at h ⊢
  rw [capacity_append]
  change replayCapacity _ (replayCapacity (gate a j B x).1 (atRows cur rows s))=_
  rw [g]
  split at h <;> rename_i he
  · rw [if_pos he]; exact push_cap h _ _
  · rw [if_neg he,Option.some.inj h]; rfl
#print axioms save_cap

theorem saves_cap (l : Calls) (h : (saves a init K H j B l (some s)).2=some t)
    (cur rows : Vec) :
    replayCapacity (saves a init K H j B l (some s)).1 (atRows cur rows s)=atRows cur rows t := by
  induction l generalizing s with
  | nil =>
    have e : s=t := Option.some.inj h
    subst s; rfl
  | cons x xs ih =>
    rw [saves] at h ⊢
    simp only [pre,capacity_append] at h ⊢
    cases e : (TraceFinal.save a init K H j B s x).2 with
    | none => rw [e] at h; cases xs <;> contradiction
    | some r =>
      rw [e] at h
      rw [save_cap e]
      exact ih h
#print axioms saves_cap

def fresh (c : Phys.Caps) (old : Nat) : TraceFinal.Caps := ⟨⟨old,c.2,0⟩,⟨0,c.1,0⟩⟩
def capsOf (s : TraceFinal.Caps) : Phys.Caps := (s.rows.cap,s.cur.cap)

theorem flush {rs : List Layer} {raw : Calls}
    (h : ActivePrefix init a K H j B rs raw) (old : Nat) (c : Phys.Caps) :
    let xs := cppSaved B rs raw
    let st := xs.foldl (storeAdd K H) blank
    let b := produced K H xs
    let q := saves a init K H j B raw (some (liveStart init blank.loc))
    ∃ w, q.2=some ⟨st.keys,st.loc,w⟩ ∧
      (advance K H old ⟨st.keys,st.loc,w⟩).2=some (switchRow xs,blank.loc) ∧
      replayCapacity q.1 (fresh c old)=⟨(fresh c old).cur,(buffers c b).1⟩ ∧
      replayCapacity (q.1++(advance K H old ⟨st.keys,st.loc,w⟩).1) (fresh c old)=
        ⟨(buffers c b).2,{(buffers c b).1 with size := 0}⟩ := by
  intro xs st b q
  obtain ⟨w,hq,ha,hc⟩ := batch_witness h old ⟨(fresh c old).cur,(buffers c b).1⟩
  have hs : replayCapacity q.1 (fresh c old)=⟨(fresh c old).cur,(buffers c b).1⟩ :=
    saves_cap raw hq (fresh c old).cur (fresh c old).rows
  exact ⟨w,hq,ha,hs,by rw [capacity_append,hs]; exact hc⟩
#print axioms flush
end P2775Temporal.Scan.FinalIntegration
