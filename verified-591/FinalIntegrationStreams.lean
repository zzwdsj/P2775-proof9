import FinalIntegrationInterleave
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem walk_neutral (xs : List Int) (i : Nat) (q w : Int) (c : TraceFinal.Caps) :
    replayCapacity (walkOps xs i q w) c=c := by
  induction xs generalizing i q w with
  | nil => rfl
  | cons x xs ih =>
    rw [walkOps,capacity_append]
    exact ih _ _ _
#print axioms walk_neutral

theorem mode_neutral (i n T H : Nat) (cs : List Layer) (on : Bool) (c : FriendCache)
    (x : Request) (w : Int) : transparentLog (modeOps i n T H cs on c x w) := by
  intro v
  unfold modeOps
  cases on <;> simp only [if_true,Bool.false_eq_true,if_false,capacity_append]
  all_goals split <;> first | rfl | (simp only [capacity_append,walk_neutral]; rfl)
#print axioms mode_neutral

theorem modes_cap (a : ForwardTables) (init : Option Label) (K H i n j B T F : Nat)
    (on : Bool) (cs : List Layer) (c : FriendCache) (xs : List Request) (s : Option LiveRows) :
    follows s (modes a init K H i n j B T F on cs c xs s) := by
  induction xs generalizing c s with
  | nil => exact skipped s (l:=[]) (fun _ => rfl)
  | cons x xs ih =>
    rw [modes]
    let z := cppRead on i n cs x c
    let u := cppExit i cs x.1.1 x.2
    let q := if max 0 (-u.b)+u.need.toNat>(F:Int) then (([],s) : TraceFinal.Run (Option LiveRows))
      else ys a init K H j B 0 (yAt i T F cs (x,z.1)) s
    have h : follows s q := by
      unfold q
      split
      · exact skipped _ (fun _ => rfl)
      · exact ys_cap a init K H j B 0 _ s
    have eq := prepend (mode_neutral i n T F cs on c x z.1) (compose h (ih z.2 q.2))
    simp only [pre,q,u,z,List.append_assoc] at eq ⊢
    exact eq
#print axioms modes_cap

theorem prefix_neutral (l : List Nat) (c : TraceFinal.Caps) :
    replayCapacity (prefixOps "p" l) c=c := by
  unfold prefixOps
  rw [capacity_append,capacity_append]
  have aux (is : List Nat) (v : TraceFinal.Caps) :
      replayCapacity (is.flatMap (fun i =>
        let p : Nat := (cppPrefix l)[i]?.getD 0
        let x : Nat := (ordered l)[i]?.getD 0
        [Op.calc "p.back()+x" [p,x,p+x],.vector "p" (.push (i+1))])) v=v := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,capacity_append]
      exact ih
  rw [aux]; rfl
#print axioms prefix_neutral

theorem stream_flush {K H old : Nat} {init : Option Label}
    {q : TraceFinal.Run (Option LiveRows)} (step : follows (some (liveStart init blank.loc)) q)
    {xs : Calls} {buf : Buf}
    (hit : q.2=some ⟨(xs.foldl (storeAdd K H) blank).keys,
      (xs.foldl (storeAdd K H) blank).loc,buf⟩)
    (good : (bindRun q (advance K H old)).2=some (switchRow xs,blank.loc)) (c : Phys.Caps) :
    let b := produced K H xs
    replayCapacity (bindRun q (advance K H old)).1 (fresh c old)=
      ⟨(buffers c b).2,{(buffers c b).1 with size := 0}⟩ := by
  intro b
  obtain ⟨r,e,h⟩ := step _ hit
  cases Option.some.inj e
  simp only [bindRun,hit,pre] at good ⊢
  rw [capacity_append,advance_capacity _ _ _ _ _ good]
  have t : replayCapacity q.1 (fresh c old)=⟨(fresh c old).cur,(buffers c b).1⟩ :=
    h (fresh c old).cur (fresh c old).rows
  rw [t]; rfl
#print axioms stream_flush

theorem station_buffer {n K H i B : Nat} {r : Layer} {rs : List Layer} {L : Calls}
    (f : CppAt n K H i (r::rs) L) (u : Located a n i (r::rs)) (st : Station r)
    (bit : r.canStop≤1) (bud : B≤infCost) (init : Option Label) (c : Phys.Caps) :
    let b := produced K H (cppSaved B rs (cppStation r rs L))
    replayCapacity (station a init K H i B r blank.loc L).1 (fresh c L.length)=
      ⟨(buffers c b).2,{(buffers c b).1 with size := 0}⟩ := by
  intro b
  have h := (station_val a init K H i B r blank.loc L).trans (f.station_live st bit bud u init)
  simp only [station,pre] at h ⊢
  rw [capacity_append,prefix_neutral]
  have loc : Located a n (i+1) rs := Located.next (cs:=[r]) (rs:=rs) u
  have hist := f.station_history u st bit init B (cppStation r rs L).length
  rw [List.take_length] at hist
  obtain ⟨w,e,_⟩ := hist
  exact stream_flush (interpret_cap _ _ _ _ _ _ _ _ (station_clean ..))
    (buf:=w) (by rw [interpret_val,station_raw,loc.station]; exact e) h c
#print axioms station_buffer
end P2775Temporal.Scan.FinalIntegration
