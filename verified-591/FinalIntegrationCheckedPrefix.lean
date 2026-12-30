import FinalIntegrationRowCursor
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i B : Nat} {rs : List Layer} {raw : Calls}

theorem selected_key {x : Item} {l : Calls} (m : x∈l) : keyOf x.1∈liveKeys l := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rcases y with ⟨t,c⟩
    rcases List.mem_cons.mp m with rfl|m
    · simp only [liveKeys]; split <;> simp_all
    · have h := ih m
      simp only [liveKeys]; split <;> simp [h]
#print axioms selected_key

theorem accepted_range (p : prefixOK a n K H i B rs raw)
    {x : Item} (m : x∈cppSaved B rs raw) : KeyRange K H (keyOf x.1) := by
  have h := (p.2 raw.length).1 zeroed
  rw [List.take_length] at h
  obtain ⟨w,e,wr,st,_⟩ := h
  apply st.2.1
  rw [st.2.2.1,List.mem_reverse]
  exact selected_key (List.mem_reverse.mpr m)
#print axioms accepted_range

theorem prefix_gate (g : Guarded a i rs raw) {x : Item} (mem : x∈raw) (B : Nat) :
    (gate a i B x).2=cppGuard B rs x ∧
    (∀ c∈gateCells B i x.1, LBCell.valid a c) ∧
    (if B<infCost then a.read i x.1=lower rs x.1 ∧ Machine ((x.2:Int)+a.read i x.1)
     else (gate a i B x).1=[.test "budget<INF" false]) := by
  obtain ⟨t,v,h,_⟩ := g x mem
  have eq : a.read i x.1=lower rs x.1 := by
    rw [← h]
    unfold ForwardTables.read tableLower operands
    dsimp only
    split <;> simp [LBCell.get]
  rw [gate_val,atGuard,eq]
  by_cases finite : B<infCost
  · simp only [finite,if_true,cppGuard,gateCells,eq,true_and]
    exact ⟨v,t.2.2.2.1⟩
  · simp [gateCells,finite,gate,cppGuard]
#print axioms prefix_gate

theorem saves_concat (a : ForwardTables) (K H i B : Nat) (l r : Calls) (s : Option LiveRows) :
    saves a zeroed K H i B (l++r) s=
      pre (saves a zeroed K H i B l s).1 (saves a zeroed K H i B r (saves a zeroed K H i B l s).2) := by
  induction l generalizing s with
  | nil => simp [pre,saves]
  | cons x xs ih =>
    cases s with
    | none => cases r <;> rfl
    | some s => simp only [List.cons_append,saves,ih,pre,List.append_assoc]
#print axioms saves_concat

def CheckedPush (K H : Nat) (s : LiveRows) (x : Item) :=
  let id := whereId K H x.1
  let old := s.loc id
  let idx := old.getD s.keys.length
  let r := if old.isNone then emptyRow zeroed else s.buf idx
  let k := x.1.a+x.1.l
  let y := (x.1.a,(cppPost x).2)
  let w := Phys.add r k y
  Index id (2*(K+1)*(K+H+1)) ∧ Index idx (if old.isNone then s.keys.length+1 else s.keys.length) ∧
    Defined r.v ∧ AddReads r k y w ∧ (∃ u, w=some u ∧ u.sz≤9) ∧
    ∃ ops, (TraceFinal.push zeroed K H s x).1=ops++[.add idx k r y w]

theorem checked_push (p : prefixOK a n K H i B rs raw) (g : Guarded a i rs raw)
    (tk : K≤999) (hh : H≤999) {l r : Calls} {x : Item} (cut : raw=l++x::r)
    (yes : cppGuard B rs x=true)
    {buf : Buf} (wr : Writes zeroed K H (cppSaved B rs l)
      ((cppSaved B rs l).foldl (storeAdd K H) blank) buf)
    (st : Stored K H ((cppSaved B rs l).foldl (storeAdd K H) blank) (cppSaved B rs l))
    (mo : Models buf ((cppSaved B rs l).foldl (storeAdd K H) blank)) :
    let s := (cppSaved B rs l).foldl (storeAdd K H) blank
    CheckedPush K H ⟨s.keys,s.loc,buf⟩ x := by
  intro s
  have mem : cppPost x∈cppSaved B rs raw := by
    rw [cut]; simp [cppSaved,List.filter_cons,yes]
  have c := p.1.1.1 _ mem
  have range := accepted_range p mem
  have safe : ∀ z∈cppSaved B rs l, z.2≤infCost := by
    intro z m
    apply Nat.le_of_lt
    apply (p.1.1.1 z _).1
    rw [cut,cppSaved,List.filter_append,List.map_append]
    exact List.mem_append_left _ m
  let id := whereId K H x.1
  let pos := s.loc id
  let idx := pos.getD s.keys.length
  let row := if pos.isNone then emptyRow zeroed else buf idx
  have rep : Rep row (s.read id) := by
    change Rep row (match pos with | none => [] | some z => s.data z)
    unfold row idx
    cases pos with
    | none => exact ⟨rfl,trivial⟩
    | some z => exact mo z
  have valid : x.1.a≤x.1.a+x.1.l ∧ (cppPost x).2≤infCost :=
    ⟨Nat.le_add_right _ _,Nat.le_of_lt c.1⟩
  have ok : RowOK infCost (x.1.a+x.1.l) (s.read id) := old_ok (x:=cppPost x) st range safe
  have k9 : x.1.a+x.1.l≤999 := Nat.le_trans range.1 tk
  obtain ⟨u,add,_,_,bound⟩ := add_ok rep ok (x:=(x.1.a,(cppPost x).2)) valid
  refine ⟨?_,?_,?_,checked_add rep ok k9 valid,⟨u,add,bound⟩,?_⟩
  · have limit := Nat.mul_le_mul (show 2*(K+1)≤2000 by omega) (show K+H+1≤1999 by omega)
    have off : whereId K H x.1<2*(K+1)*(K+H+1) := c.2.2.2.1
    unfold Index
    omega
  · have pref := p.2 l.length
    rw [cut,List.take_left] at pref
    change Index idx (if pos.isNone then s.keys.length+1 else s.keys.length)
    unfold idx pos
    cases e : s.loc id with
    | none => exact pref.2.2.2.1 _ e
    | some t => exact pref.2.2.1 _ _ e
  · change Defined row.v
    unfold row
    split
    · exact fun _ _ => ⟨_,rfl⟩
    · exact initialized wr _
  · unfold TraceFinal.push
    dsimp only
    have last (l : Log) (x y : Op) : l++[x,y]=(l++[x])++[y] := by simp
    rw [last]
    exact ⟨_,rfl⟩
#print axioms checked_push

end P2775Temporal.Scan.FinalIntegration
