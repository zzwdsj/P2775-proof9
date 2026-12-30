import FinalIntegrationRowTape
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem walk_tape (xs : List Int) (i : Nat) (q w : Int) :
    strip event (walkOps xs i q w)=[] := by
  induction xs generalizing i q w with
  | nil => rfl
  | cons x xs ih => rw [walkOps,strip_app,ih]; rfl
#print axioms walk_tape

theorem mode_tape (i n T H : Nat) (cs : List Layer) (on : Bool) (c : FriendCache)
    (x : Request) (w : Int) : tape (modeOps i n T H cs on c x w)=[] := by
  simp only [tape,modeOps,strip_app,strip_ite,walk_tape]
  sweep_tape
#print axioms mode_tape
theorem modes_rows (a : ForwardTables) (init : Option Label) (K H i n j B T F : Nat)
    (on : Bool) (cs : List Layer) (c : FriendCache) (xs : List Request) (s : Option LiveRows) :
    orderedRows s (modes a init K H i n j B T F on cs c xs s) := by
  induction xs generalizing c s with
  | nil => exact skip_rows s (l:=[]) rfl
  | cons x xs ih =>
    rw [modes]
    let z := cppRead on i n cs x c
    let u := cppExit i cs x.1.1 x.2
    let q := if max 0 (-u.b)+u.need.toNat>(F:Int) then (([],s) : TraceFinal.Run (Option LiveRows))
      else ys a init K H j B 0 (yAt i T F cs (x,z.1)) s
    have h : orderedRows s q := by
      unfold q
      split
      · exact skip_rows _ rfl
      · exact ys_rows a init K H j B 0 _ s
    have eq := pre_rows (mode_tape i n T F cs on c x z.1) (join_rows h (ih z.2 q.2))
    simp only [pre,q,u,z,List.append_assoc] at eq ⊢
    exact eq
#print axioms modes_rows

theorem emit_tape (row n : Nat) (xs : Calls) :
    strip event (emitOps row n xs)=pushes .cur n xs.length := by
  unfold emitOps
  generalize xs.length=k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,strip_app,strip_app]
    rw [strip_app,show strip event [.test "i<sz" false]=[] from rfl,List.append_nil] at ih
    rw [ih,push_join,List.append_assoc]
    rfl
#print axioms emit_tape
theorem drain_tape (K H : Nat) (buf : Buf) (i n : Nat) (loc : Locations)
    (ks : List RowKey) {xs : Calls} {post : Locations}
    (h : liveAdvance K H buf i loc ks=some (xs,post)) :
    strip event (TraceFinal.drain K H buf i n loc ks).1=pushes .cur n xs.length := by
  induction ks generalizing i n loc xs with
  | nil =>
    rw [liveAdvance] at h
    have e := (Prod.mk.inj (Option.some.inj h)).1
    rw [← e]; rfl
  | cons k ks ih =>
    rw [liveAdvance] at h
    rw [TraceFinal.drain]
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
          (xs:=ys) (by rw [← h.2]; exact t)
        unfold z at tail
        simp only [pre,strip_app,emit_tape,List.length_append,tail]
        rw [push_join]; rfl
#print axioms drain_tape

def flushing (old : Nat) (b : Phys.Batch) : List Change :=
  pushes .row 0 b.1 ++ [.cur (.clear old),.cur (.reserveIf b.1)] ++
  pushes .cur 0 b.2 ++ [.row (.clear b.1)]

theorem flush_tape {K H old : Nat} {init : Option Label}
    {q : TraceFinal.Run (Option LiveRows)} (step : orderedRows (some (liveStart init blank.loc)) q)
    {xs : Calls} {buf : Buf}
    (hit : q.2=some ⟨(xs.foldl (storeAdd K H) blank).keys,
      (xs.foldl (storeAdd K H) blank).loc,buf⟩)
    (good : (bindRun q (advance K H old)).2=some (switchRow xs,blank.loc)) :
    strip event (bindRun q (advance K H old)).1=flushing old (produced K H xs) := by
  obtain ⟨r,e,h⟩ := step _ hit
  cases Option.some.inj e
  change [] ++ strip event q.1=_ at h
  rw [List.nil_append] at h
  simp only [bindRun,hit,pre] at good ⊢
  rw [advance_val] at good
  simp only [TraceFinal.advance,strip_app,h,drain_tape _ _ _ _ _ _ _ good,flushing,produced,
    List.append_assoc]
  rfl
#print axioms flush_tape
end P2775Temporal.Scan.FinalIntegration
