import RushFrontSafeSlots
namespace P2775Temporal.Scan.FinalIntegration.RushFrontSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {n K H i j B C : Nat} {rs cs : List Layer} {raw L : Calls}

def GoodAdd (e : Op) : Prop := match e with
  | .add idx k r x out => Defined r.v ∧ AddReads r k x out ∧
      ∃ u, out=some u ∧ Phys.add r k x=some u ∧ SlotUpdate r k x u
  | _ => False

theorem push_good {s : LiveRows} {x : Item} (h : CheckedPush K H s x) :
    ∀ e∈(TraceFinal.push zeroed K H s x).1.filter isAdd, GoodAdd e := by
  obtain ⟨_,_,d,reads,⟨u,eq,_⟩,_⟩ := h
  have ok := reads
  rw [eq] at ok
  have su := slot_update d ok
  intro e he
  unfold TraceFinal.push at he
  dsimp only at he
  have newClean (b : Bool) (k i : Nat) :
      (if b then [Op.whereWrite k (some i),.vector "rows" (.push i)] else []).filter isAdd=[] := by
    cases b <;> rfl
  rw [List.filter_append,List.filter_append,newClean] at he
  simp only [List.append_nil,List.filter_cons,isAdd,Bool.false_eq_true,if_false,if_true,
    List.filter_nil,List.nil_append,List.mem_singleton] at he
  subst e
  exact ⟨d,reads,u,eq,eq,su⟩
#print axioms push_good

theorem tight_origin {s t : Option LiveRows} {es : Log} {e : Op}
    (h : Tight a K H j B raw s es t) (m : e∈es.filter isAdd) :
    ∃ l x r, raw=l++x::r ∧
      e∈(maybeSave a zeroed K H j B x (l.foldl (pushChecked zeroed K H (atGuard a j B)) s)).1.filter isAdd := by
  induction h with
  | done c => rw [show _=[] from c] at m; contradiction
  | @call s t x xs es p c _ ih =>
    rw [List.filter_append,List.filter_append,show _=[] from c,List.nil_append] at m
    rcases List.mem_append.mp m with m|m
    · exact ⟨[],x,xs,rfl,m⟩
    obtain ⟨l,y,r,eq,v⟩ := ih m
    have aeq : (maybeSave a zeroed K H j B x s).2=pushChecked zeroed K H (atGuard a j B) s x := by
      cases s with
      | none => unfold pushChecked; split <;> rfl
      | some s => exact save_val ..
    rw [aeq] at v
    exact ⟨x::l,y,r,congrArg (List.cons x) eq,v⟩
#print axioms tight_origin

theorem checked_adds {es : Log} {t : Option LiveRows}
    (h : Tight a K H j B raw (some (liveStart zeroed blank.loc)) es t)
    (c : RowCalls a K H j B rs raw es) :
    ∀ e∈es.filter isAdd, GoodAdd e := by
  intro e m
  obtain ⟨l,x,r,eq,mem⟩ := tight_origin h m
  obtain ⟨buf,same,_,_,_,_,_,_,g⟩ := c.2 l x r eq
  rw [same] at mem
  change e∈(TraceFinal.save a zeroed K H j B _ x).1.filter isAdd at mem
  have clean : (Op.arg "save" x::(gate a j B x).1).filter isAdd=[] := by
    unfold gate; split <;> rfl
  split at g
  · rw [g.1,List.filter_append,clean,List.nil_append] at mem
    exact push_good g.2 _ mem
  · rw [g] at mem
    exact False.elim (List.not_mem_nil (a:=e) (clean ▸ mem))
#print axioms checked_adds

theorem part_adds {v : Part} (h : ExactPart a n K H v) (c : SaveCover a n K H v) :
    ∀ e∈(expand a zeroed n K H v).filter isAdd, GoodAdd e := by
  cases v with
  | stop | last =>
    intro e m
    rw [show _=[] from h] at m
    contradiction
  | st | co =>
    obtain ⟨t,run⟩ := h
    exact checked_adds run c
#print axioms part_adds

-- A successful batch still emits the identical sequence when all live rows
-- are relocated, then cur is relocated at an arbitrary push boundary.
def Emission (a : ForwardTables) (K H j B : Nat) (rs : List Layer) (raw : Calls) :=
  let xs := cppSaved B rs raw
  let st := xs.foldl (storeAdd K H) blank
  ∃ buf, (saves a zeroed K H j B raw (some (liveStart zeroed blank.loc))).2=
      some ⟨st.keys,st.loc,buf⟩ ∧
    (∀ t, Defined (buf t).v) ∧
    (∀ t i, i<9 → (moveRows buf st.keys.length t).v i=(buf t).v i) ∧
    (TraceFinal.drain K H (moveRows buf st.keys.length) 0 0 st.loc st.keys).2=
      some (switchRow xs,blank.loc) ∧
    ∀ l r : Calls, switchRow xs=l++r → l.map copyItem++r=switchRow xs

theorem emission (p : prefixOK a n K H j B rs raw) : Emission a K H j B rs raw := by
  have h := (p.2 raw.length).1 zeroed
  rw [List.take_length] at h
  obtain ⟨buf,e,w,_,out⟩ := prefix_state h
  refine ⟨buf,e,initialized w,fun t i _ => by rw [move_rows],?_,?_⟩
  · rw [move_rows,drain_val]; exact out
  · intro l r cut; rw [move_cur,cut]
#print axioms emission

def Emits (a : ForwardTables) (n K H : Nat) : Part → Prop
  | .st i B r rs L => Emission a K H i B rs (cppStation r rs L)
  | .co i B _ cs rs L => Emission a K H (i+cs.length-1) B rs (cppCorridor i n B cs rs L)
  | _ => True

theorem emits {v : Part} (ok : checked a n K H v) : Emits a n K H v := by
  cases v with
  | st => exact emission ok.2.2
  | co => exact emission ok.2.2.2.1
  | stop | last => trivial
#print axioms emits

end P2775Temporal.Scan.FinalIntegration.RushFrontSafe
