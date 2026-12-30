import LastCoverCorridor
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def terminalArgs (r : Layer) (B ans : Nat) (t : EntryState) (v : Nat) : List Obs :=
  let g := t.need.toNat
  let z : Pick := ⟨g,0,0,t.a,0⟩
  let o := own r t z
  let m := 1-(t.a:Int)-t.b-o
  let ds' := ds r z
  [check 248 [] true,⟨248,.fetch,[t.a,t.l,t.b,g,v]⟩,check 249 [t.l] (decide (t.l≠0))] ++
  if t.l≠0 then [⟨249,.jump,[]⟩] else
  [check 249 [t.a,1] (decide (t.a>1))] ++
  if t.a>1 then [⟨249,.jump,[]⟩] else
  giveTests 250 r g ++ [⟨250,.arithmetic,[g,dc r z,ds']⟩] ++ centerTests 251 r t ++
  [⟨251,.arithmetic,[o+dc r z,dc r z,o]⟩,
   ⟨252,.arithmetic,[1,t.a,1-(t.a:Int),t.b,1-(t.a:Int)-t.b,o,m]⟩,
   check 253 [m,0] (decide (0≤m))] ++
  if m<0 then [] else
  [check 253 [m,ds',m+ds',r.side.length] (decide (m+ds'≤(r.side.length:Int)))] ++
  if m+ds'>(r.side.length:Int) then [] else
    let w := (cppPrefix r.side)[m.toNat+ds']?.getD 0
    let val := v+w+g*(r.idx-1)
    [⟨254,.fetch,[m,ds',m+ds',w]⟩,⟨254,.arithmetic,[v,w,v+w,g,r.idx,r.idx-1,g*(r.idx-1),val]⟩,
      check 255 [val,B] (decide (val≤B))] ++
    if val≤B then [⟨255,.store,[ans,val,min ans val]⟩] else []

def finalRows (r : Layer) (B : Nat) : Nat → Calls → Reel
  | _,[] => test 248 [] false
  | ans,(t,v)::xs =>
    let q := terminalOne r B ans t v
    marks (terminalArgs r B ans t v) ++ keep q.1 ++ see 248 .step [] ++
    finalRows r B (q.2.foldl min ans) xs

@[simp] theorem final_view (r B ans L) : view (finalRows r B ans L)=(terminal r B ans L).1 := by
  induction L generalizing ans with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [finalRows,terminal]
    simp only [view_cat,marks_view,view_keep,view_see,List.nil_append,List.append_nil,ih]

def scoreArgs (a : ForwardTables) (j : Nat) (C : Option Nat) :
    Calls → Nat → Nat → List Obs
  | [],i,_ => [check (if C.isSome then 388 else 375) [i] false]
  | x::xs,i,c =>
    let lineNo : Fin 429 := if C.isSome then 388 else 375
    let t := x.1
    let k := t.a+t.l
    let u := x.2+a.read j t
    let s := scoreAt a j x
    [check lineNo [i] true,⟨lineNo,.fetch,[i,t.a,t.l,t.b,t.need.toNat,x.2]⟩,
      ⟨if C.isSome then 389 else 376,.arithmetic,[t.a,t.l,k]⟩] ++
    lowerArgs a j t ++ [⟨if C.isSome then 390 else 377,.arithmetic,
      [x.2,a.read j t,u,k,(u:Int)-k,t.b,t.b.natAbs,(u:Int)-k-t.b.natAbs]⟩] ++
    match C with
    | none => ⟨377,.store,[c,s,min c s]⟩::⟨375,.step,[i,i+1]⟩::
        scoreArgs a j none xs (i+1) (min c s)
    | some b =>
      [check 390 [s,b] (decide (s≤b))] ++
      (if s≤b then [⟨391,.store,[c,i,t.a,t.l,t.b,t.need.toNat,x.2]⟩,⟨391,.step,[c,c+1]⟩] else []) ++
      ⟨388,.step,[i,i+1]⟩::scoreArgs a j C xs (i+1) (if s≤b then c+1 else c)

def limitArgs (a : ForwardTables) (i n : Nat) (p : Trials) (cs : List Layer)
    (cur : Calls) (B : Nat) : List Obs :=
  let j := i+cs.length-1
  let low := p.low<2 ∧ B=24*n
  let high := p.high<3 ∧ B=infCost
  [check 372 [n,80] (decide (80≤n))] ++ if n<80 then [] else
  [check 372 [0] true,check 372 [i,1] (decide (i=1))] ++ if i≠1 then [] else
  [check 372 [j,n,8,n/8] (decide (j≥n/8))] ++ if j<n/8 then [] else
  [check 372 [cur.length] (!cur.isEmpty)] ++ if cur.isEmpty then [] else
  [check 373 [p.low,2] (decide (p.low<2))] ++
  (if p.low<2 then [check 373 [B,n,24*n] (decide (B=24*n))] else []) ++
  (if low then [] else [check 373 [p.high,3] (decide (p.high<3))] ++
    if p.high<3 then [check 373 [B,infCost] (decide (B=infCost))] else []) ++
  if low ∨ high then
    let best := cur.foldl (fun b x => min b (scoreAt a j x)) infCost
    let t := if B=infCost then p.high else p.low
    let m := if B=infCost then 24 else 6
    let prev := if B=infCost then p.lastHigh else p.lastLow
    let de := if t=0 then n else if t=1 then 3*n/2 else 3*n
    let bound := cppTrialBound n B p best
    [⟨374,.store,[infCost]⟩] ++ scoreArgs a j none cur 0 infCost ++
    [check 379 [B,infCost] (decide (B=infCost)),check 380 [t] (decide (B=infCost)),
     check 381 [t,0] (decide (t=0))] ++
    (if t=0 then [] else [check 381 [t,1] (decide (t=1)),⟨381,.arithmetic,[3,n,3*n]⟩]) ++
    [⟨381,.store,[de]⟩,check 382 [] (decide (B=infCost)),
     ⟨382,.arithmetic,[m,n,m*n,m*n+1,prev,n/2,prev+n/2,max (m*n+1) (prev+n/2),best,de,best+de,bound]⟩,
     check 383 [bound,B,n,n/2,(B:Int)-(n/2:Nat)] (decide (bound<B-n/2))] ++
    if bound<B-n/2 then
      [check 384 [] (decide (B=infCost)),⟨if B=infCost then 384 else 385,.store,[t,t+1,bound]⟩,
       ⟨386,.store,[bound]⟩,⟨387,.store,[0]⟩] ++ scoreArgs a j (some bound) cur 0 0 ++
       [⟨393,.call,[(trimLive a j bound [] [] cur).length]⟩]
    else []
  else []

def atStation (a : ForwardTables) (r : Layer) : List Obs :=
  [⟨246,.arithmetic,[r.side.length+1,r.side.length]⟩,⟨246,.fetch,[r.idx,r.realHole.toNat]⟩,
    check 246 [r.idx,a.D] (decide (r.idx<a.D))] ++
  (if r.idx<a.D then [check 246 [r.canStop] (decide (0<r.canStop))] else []) ++
  [check 247 [r.idx,a.D] r.terminal] ++ if r.terminal then [check 247 [0] true] else []

def dispatchArgs (a : ForwardTables) (i : Nat) (L : Calls) : List Obs :=
  [check 366 [i,a.D] (decide (i≤a.D)),check 366 [L.length] (!L.isEmpty),
   check 367 [i,a.D] (decide (i=a.D))]

def frontSrc (a : ForwardTables) (n K H : Nat) : Part → Reel
  | .stop => test 366 [] true ++ test 366 [0] false ++ keep [.test "cur.empty" true]
  | .last r B L =>
    marks (dispatchArgs a r.idx L) ++ see 367 .step [r.idx,r.idx+1] ++
    keep [.test "i==D" true] ++ prefixSrc "p" r.side ++ marks (atStation a r) ++
    finalRows r B infCost L ++ see 258 .call [L.length] ++ see 259 .leave [] ++
    test 366 [r.idx+1,a.D] false ++
    keep [.vector "cur" (.clear L.length),.vector "p" .drop,.test "i<=D" false]
  | .st i B r _ L =>
    let c := stationSource r (a.count targets (i+1)) (a.count holes (i+1)) L
    let q := execute a K H i B c (some (liveStart zeroed blank.loc))
    marks (dispatchArgs a i L) ++ test 367 [i,r.canStop] true ++ see 367 .step [i,i+1] ++
    keep [.test "i==D" false,.test "side.size" true] ++ prefixSrc "p" r.side ++
    marks (atStation a r) ++ finishBatch K H L.length q ++ see 292 .leave [] ++ keep [.vector "p" .drop]
  | .co i B p cs tail L =>
    let j := i+cs.length-1
    let cur := outputRows i n B cs tail L
    let C := limitAt a i n p cs cur B
    marks (dispatchArgs a i L) ++ test 367 [i,0] false ++ test 367 [0] false ++
    see 369 .store [i] ++
    marks ((List.range (cs.length-1)).flatMap fun (k : Nat) =>
      [check 370 [i+k,i+k+1,a.D] true,check 370 [i+k+1,0] true,⟨370,.step,[i+k,i+k+1]⟩]) ++
    test 370 [j,j+1,a.D] (decide (j+1<a.D)) ++
    (if j+1<a.D then test 370 [j+1] false else []) ++
    keep [.test "i==D" false,.test "side.size" false,.calc "corridor" [i,j]] ++
    chainSrc a K H i n B cs L ++ marks (limitArgs a i n p cs cur B) ++
    keep (limitOps a i n p cs cur B) ++
    keep (if C<B then [.calc "budget" [C]]++scanScores a j (some C) cur 0 0++
      [.vector "cur" (.resize (trimLive a j C [] [] cur).length)] else []) ++ see 396 .store [j,j+1]

@[simp] theorem front_view (a n K H t) :
    view (frontSrc a n K H t)=expand a zeroed n K H t := by
  cases t <;> simp only [frontSrc,expand,view_cat,view_see,marks_view,view_test,view_keep,
    view_if,view_nil,ite_self,List.nil_append,List.append_nil,prefix_view,final_view,
    chain_view,batch_view,execute_view,station_projection,station,pre,List.append_assoc]

#print axioms final_view
#print axioms front_view
end P2775Temporal.Scan.FinalIntegration.LastCover
