import TraceFinalInterface
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

theorem batch_add (s : Vec) (a b : Nat) : (s.batch a).batch b=s.batch (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Vec.push ih
#print axioms batch_add

theorem emit_capacity (s : Caps) (row n : Nat) (xs : Calls) :
    replayCapacity (emitOps row n xs) s=⟨s.cur.batch xs.length,s.rows⟩ := by
  unfold replayCapacity emitOps
  rw [List.foldl_append]
  change ((List.range xs.length).flatMap (fun (i : Nat) =>
    [Op.calc "v[i]" [row,i],.vector "cur" (.push (n+i))])).foldl capacity s =
      Caps.mk (s.cur.batch xs.length) s.rows
  generalize xs.length=k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.foldl_append,ih]
    rfl
#print axioms emit_capacity

theorem drain_capacity (K H : Nat) (buf : Buf) (i n : Nat) (loc : Locations)
    (ks : List RowKey) (s : Caps) {xs : Calls} {post : Locations}
    (h : liveAdvance K H buf i loc ks=some (xs,post)) :
    replayCapacity (drain K H buf i n loc ks).1 s=⟨s.cur.batch xs.length,s.rows⟩ := by
  induction ks generalizing i n loc s xs with
  | nil =>
    rw [liveAdvance] at h
    have e := (Prod.mk.inj (Option.some.inj h)).1
    rw [← e]; rfl
  | cons k ks ih =>
    rw [liveAdvance] at h
    rw [drain]
    cases e : dump (buf i).v 0 (buf i).sz with
    | none => simp [e] at h
    | some l =>
      let z := fun j => if j=keyId K H k then none else loc j
      cases t : liveAdvance K H buf (i+1) z ks with
      | none =>
        unfold z at t
        simp [e,t] at h
      | some r =>
        rcases r with ⟨ys,w⟩
        unfold z at t
        simp only [e,t,Option.bind_eq_bind,Option.some_bind,Option.some.injEq,
          Prod.mk.injEq] at h
        rw [← h.1]
        have tail := ih (i+1) (n+(Phys.pack k l).length) z
          ⟨s.cur.batch (Phys.pack k l).length,s.rows⟩ (xs:=ys) (by rw [← h.2]; exact t)
        simp only [pre,capacity_append,emit_capacity,List.length_append]
        rw [← batch_add]
        exact tail
#print axioms drain_capacity

theorem advance_capacity (K H old : Nat) (r : LiveRows) (s : Caps)
    {xs : Calls} {post : Locations} (h : (advance K H old r).2=some (xs,post)) :
    replayCapacity (advance K H old r).1 s =
      ⟨(Vec.mk 0 (max s.cur.cap r.keys.length) s.cur.moved).batch xs.length,
        {s.rows with size := 0}⟩ := by
  rw [advance_val] at h
  simp only [advance,capacity_append,drain_capacity K H r.buf 0 0 r.loc r.keys _ h]
  rfl
#print axioms advance_capacity

-- Exact cur/rows shape for each certified segment, before any trim.
theorem batch_witness {a : ForwardTables} {K H j B : Nat} {rs : List Layer}
    {raw : Calls} {init : Option Label} (h : ActivePrefix init a K H j B rs raw)
    (old : Nat) (s : Caps) :
    let accepted := cppSaved B rs raw
    let t := accepted.foldl (storeAdd K H) blank
    let xs := switchRow accepted
    ∃ w, (saves a init K H j B raw (some (liveStart init blank.loc))).2=
          some ⟨t.keys,t.loc,w⟩ ∧
      (advance K H old ⟨t.keys,t.loc,w⟩).2=some (xs,blank.loc) ∧
      replayCapacity (advance K H old ⟨t.keys,t.loc,w⟩).1 s =
        ⟨(Vec.mk 0 (max s.cur.cap t.keys.length) s.cur.moved).batch xs.length,
          {s.rows with size := 0}⟩ := by
  obtain ⟨w,e,_,_,out⟩ := prefix_state h
  intro accepted t xs
  have q : (advance K H old ⟨t.keys,t.loc,w⟩).2=some (xs,blank.loc) :=
    (advance_val ..).trans out
  exact ⟨w,e,q,advance_capacity _ _ _ _ _ q⟩
#print axioms batch_witness

end P2775Temporal.Scan.TraceFinal
