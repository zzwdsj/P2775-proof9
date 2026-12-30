import LastCoverLive
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- The slot read precedes construction of State. The physical dump supplies
-- exactly the labels seen on this iteration, in slot order.
def emitSrc (row n : Nat) (k : RowKey) (l : List Label) : Reel :=
  let xs := Phys.pack k l
  see 140 .store [0] ++
  (List.range xs.length).flatMap (fun (i : Nat) =>
    let z := l[i]?.getD (0,0)
    test 140 [i,l.length] (decide (i<l.length)) ++
    see 141 .fetch [row,i,z.1,z.2] ++ keep [.calc "v[i]" [row,i]] ++
    see 142 .call [z.1,k.1,(k.1:Int)-z.1,k.2.1,k.2.2.toNat,z.2] ++
    keep [.vector "cur" (.push (n+i))] ++ see 140 .step [i,i+1]) ++
  test 140 [l.length,l.length] false ++ keep [.test "i<sz" false]

@[simp] theorem emit_view (row n k l) : view (emitSrc row n k l)=emitOps row n (Phys.pack k l) := by
  simp only [emitSrc,emitOps,view_cat,view_see,view_test,view_many,view_keep,List.nil_append,
    List.append_nil,List.cons_append]

def drainSrc (K H : Nat) (buf : Buf) : Nat → Nat → Locations → List RowKey → Reel
  | _,_,_,[] => test 132 [] false
  | i,n,loc,k::ks =>
    let id := keyId K H k
    let z := fun h => if h=id then none else loc h
    test 132 [i] true ++ see 132 .fetch [i,k.1,k.2.1,k.2.2.toNat,(buf i).sz] ++
    marks (idArgs K H k) ++ see 133 .store [id,-1] ++ keep [.whereWrite id none] ++
    match dump (buf i).v 0 (buf i).sz with
    | none => []
    | some l => emitSrc i n k l ++ see 132 .step [i,i+1] ++
        drainSrc K H buf (i+1) (n+(Phys.pack k l).length) z ks

@[simp] theorem drain_view (K H buf i n loc ks) :
    view (drainSrc K H buf i n loc ks)=(TraceFinal.drain K H buf i n loc ks).1 := by
  induction ks generalizing i n loc with
  | nil => rfl
  | cons k ks ih =>
    rw [drainSrc,TraceFinal.drain]
    cases dump (buf i).v 0 (buf i).sz <;>
      simp only [view_cat,view_test,view_see,marks_view,view_keep,view_nil,emit_view,
        ih,List.nil_append,List.append_nil,pre]

def advanceSrc (K H old : Nat) (s : LiveRows) : Reel :=
  see 130 .call [old] ++ keep [.vector "cur" (.clear old),.vector "cur" (.reserveIf s.keys.length)] ++
  drainSrc K H s.buf 0 0 s.loc s.keys ++
  see 145 .call [s.keys.length] ++ keep [.vector "rows" (.clear s.keys.length)]

@[simp] theorem advance_view (K H old s) :
    view (advanceSrc K H old s)=(TraceFinal.advance K H old s).1 := by
  simp only [advanceSrc,TraceFinal.advance,view_cat,view_see,view_keep,drain_view,
    List.nil_append,List.append_nil]

-- reserveIf is a model marker. Only a strict capacity deficit calls reserve.
def reserve (c : TraceFinal.Caps) (o : Op) : List Obs :=
  match o with
  | .vector "cur" (.reserveIf n) =>
    [check 131 [c.cur.cap,n] (decide (c.cur.cap<n))] ++
    if c.cur.cap<n then [⟨131,.call,[n]⟩] else []
  | _ => []

def capacityPass : TraceFinal.Caps → Reel → Reel
  | _,[] => []
  | c,.inl e::xs => .inl e::capacityPass c xs
  | c,.inr o::xs => marks (reserve c o) ++ (.inr o::capacityPass (capacity c o) xs)

theorem cap_view (c : TraceFinal.Caps) (l : Reel) : view (capacityPass c l)=view l := by
  induction l generalizing c with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | inl e => exact ih c
    | inr o =>
      rw [capacityPass,view_cat,marks_view,List.nil_append]
      exact congrArg (List.cons o) (ih _)

theorem cap_cut (c : TraceFinal.Caps) (x y : Reel) :
    capacityPass c (x++y)=capacityPass c x++capacityPass (replayCapacity (view x) c) y := by
  induction x generalizing c with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | inl e =>
      rw [List.cons_append,capacityPass,capacityPass,ih]; rfl
    | inr o =>
      rw [List.cons_append,capacityPass,capacityPass,ih,List.append_assoc]; rfl

def prefixSrc (name : String) (l : List Nat) : Reel :=
  see 15 .enter [l.length] ++ see 16 .call [l.length] ++ see 17 .store [1,0] ++
  keep [.vector (name++".copy") (.make l.length),.sort name l (ordered l),.vector name (.make 1)] ++
  (List.range l.length).flatMap (fun (i : Nat) =>
    let v := (cppPrefix l)[i]?.getD 0
    let x := (ordered l)[i]?.getD 0
    test 18 [i,l.length] (decide (i<l.length)) ++ see 18 .fetch [i,x,i+1,i,v] ++
    see 18 .arithmetic [v,x,v+x] ++ keep [.calc "p.back()+x" [v,x,v+x],.vector name (.push (i+1))] ++
    see 18 .step [i,i+1]) ++
  test 18 [l.length,l.length] false ++ see 19 .leave [l.length+1] ++
  keep [.test (name++".loop") false,.vector (name++".copy") .drop]

@[simp] theorem prefix_view (name l) : view (prefixSrc name l)=prefixOps name l := by
  simp only [prefixSrc,prefixOps,view_cat,view_see,view_test,view_many,view_keep,
    List.nil_append,List.append_nil]

def finishBatch (K H old : Nat) (q : Reel × Option LiveRows) : Reel :=
  q.1 ++ match q.2 with
    | none => []
    | some s => advanceSrc K H old s

theorem batch_view (K H old : Nat) (q : Reel × Option LiveRows) :
    view (finishBatch K H old q)=
    (bindRun (view q.1,q.2) (TraceFinal.advance K H old)).1 := by
  unfold finishBatch bindRun
  cases q.2 <;> simp [pre]

def stationRun (a : ForwardTables) (K H i B : Nat) (r : Layer) (L : Calls) : Reel :=
  let raw := stationSource r (a.count targets (i+1)) (a.count holes (i+1)) L
  let q := execute a K H i B raw (some (liveStart zeroed blank.loc))
  prefixSrc "p" r.side ++ finishBatch K H L.length q

theorem station_run (a K H i B r L) :
    view (stationRun a K H i B r L)=(station a zeroed K H i B r blank.loc L).1 := by
  simp only [stationRun,view_cat,prefix_view,batch_view,execute_view,station_projection,station,pre]

#print axioms emit_view
#print axioms drain_view
#print axioms advance_view
#print axioms cap_view
#print axioms cap_cut
#print axioms prefix_view
#print axioms batch_view
#print axioms station_run
end P2775Temporal.Scan.FinalIntegration.LastCover
