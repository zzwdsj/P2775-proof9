import LastCoverTrace
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Predicate operands are in short-circuit order. The optional right operand
-- is absent on the skipped path, including for the hidden give && real.
def centerTests (i : Fin 429) (r : Layer) (t : EntryState) : List Obs :=
  [⟨i,.guard r.realHole,[r.realHole.toNat]⟩] ++
  if r.realHole then [] else
    [⟨i,.guard (decide (r.idx=1)),[r.idx,1]⟩] ++
    if r.idx=1 then [⟨i,.guard t.need,[t.need.toNat]⟩] else []

def giveTests (i : Fin 429) (r : Layer) (d : Nat) : List Obs :=
  [⟨i,.guard (decide (d≠0)),[d]⟩] ++
  if d=0 then [] else [⟨i,.guard r.realHole,[r.realHole.toNat]⟩]

def yProbe (k T y : Nat) : TraceFinal.Run Bool :=
  ([.calc "K" [k,y,k+y],.test "K>T" (decide (k+y>T))],decide (k+y≤T))

def yDetails (k T y : Nat) : List Obs :=
  [⟨276,.arithmetic,[k,y,k+y]⟩,⟨277,.guard (decide (k+y>T)),[k+y,T]⟩]

def stationSource (r : Layer) (T H : Nat) (L : Calls) : Scene :=
  each 261 L fun (t,v) =>
  see 261 .fetch [t.a,t.l,t.b,t.need.toNat,v] ++ marks (centerTests 262 r t) ++
  logAt [.arg "station" (t,v),.calc "center" [r.realHole.toNat,r.idx,t.need.toNat]] ++
  fromZero 263 t.need.toNat fun d =>
    let av := (H:Int)-(t.need.toNat-d:Nat)
    let z0 : Pick := ⟨d,0,0,0,0⟩
    let o := own r t z0
    marks (giveTests 264 r d) ++
    see 264 .arithmetic [d,dc r z0,ds r z0,t.need.toNat,(t.need.toNat:Int)-d] ++
    see 265 .fetch [r.idx,r.idx+1,H,av,r.idx,r.idx+1,T] ++
    test 266 [av,0] (decide (av<0)) ++
    logAt [.calc "give dc ds N" [d,dc r z0,ds r z0,t.need.toNat-d],
      .read "holes" (r.idx+1) H,.calc "available" [av],.read "tasks" (r.idx+1) T,
      .test "available<0" (decide (av<0))] ++
    if av<0 then see 266 .jump [d] else
      let v0 := v+d*(r.idx-1)
      see 267 .arithmetic [v,d,r.idx,(r.idx:Int)-1,d*(r.idx-1),v0] ++
      logAt [.calc "v0 own" [d*(r.idx-1),v0,o]] ++
      test 268 [0] false ++ see 268 .store [o+dc r z0,dc r z0,o] ++
      test 268 [o,o] true ++
      (fromZero 269 r.canStop fun s =>
        see 270 .arithmetic [1,s,1+s] ++ see 271 .arithmetic [t.a,1+s,min t.a (1+s)] ++
        fromZero 271 (min t.a (1+s)) fun x =>
          let z : Pick := ⟨d,0,s,x,0⟩
          let b0 := t.b+own r t z-(1+(s:Int))+x
          let lo := max 0 (-av-b0)
          let k := t.a+t.l-x
          see 272 .arithmetic [t.a,x,(t.a:Int)-x,s,t.l,s*t.l,t.a-x+s*t.l,t.a+t.l,k] ++
          see 273 .arithmetic [t.b,o,t.b+o,1+s,t.b+o-(1+(s:Int)),x,b0] ++
          see 274 .arithmetic [av,-av,b0,-av-b0,0,lo] ++
          logAt [.calc "stop cnt x a1 k0 b0 minm" [s,1+s,x,t.a-x,s*t.l,t.a-x+s*t.l,k,b0,lo]] ++
          see 275 .store [0] ++
          untilBreak 275 "y<=cnt" (1+s) (yProbe k T) (fun y => marks (yDetails k T y)) (fun y =>
            let hi := min ((r.side.length:Int)-ds r z) ((T:Int)-(k+y:Nat)-b0)
            let ex := s*3+(if y=2 then 1 else 0)
            let dis := if s≠0 ∧ x<1+s then 2 else 0
            see 278 .arithmetic [r.side.length,ds r z,(r.side.length:Int)-ds r z,T,k+y,
              (T:Int)-(k+y:Nat),b0,(T:Int)-(k+y:Nat)-b0,hi] ++
            test 279 [y,2] (decide (y=2)) ++ see 279 .arithmetic [s,s*3,ex] ++
            test 280 [s] (decide (s≠0)) ++
            (if s=0 then [] else test 280 [x,1+s] (decide (x<1+s))) ++
            logAt [.calc "maxm extra dis" [hi,ex,dis]] ++
            countUp 281 lo hi (fun m =>
              let q := m+ds r z
              let w := (cppPrefix r.side)[q]?.getD 0
              let rebate := if m>0 then dis else 0
              see 282 .fetch [m,ds r z,q,w] ++ test 282 [m,0] (decide (m>0)) ++
              see 282 .arithmetic [v0,w,v0+w,ex,v0+w+ex,rebate,((v0+w+ex:Nat):Int)-rebate] ++
              logAt [.test "m<=maxm" true,.read "p" q w,.calc "fee" [v0+w,v0+w+ex,rebate]] ++
              test 283 [r.idx] r.terminal ++ see 284 .call [r.idx,t.a-x+s*t.l,k+y,b0,m,b0+m,
                t.need.toNat-d,((v0+w+ex:Nat):Int)-rebate] ++
              storeAt (cppStationArg r t v ⟨d,m,s,x,y⟩)) ++
            logAt [.test "m<=maxm" false]) (List.range (1+s+1))) ++
      see 268 .step [o,o+1] ++ test 268 [o+1,o] false

theorem station_projection (r : Layer) (T H : Nat) (L : Calls) :
    view (stationSource r T H L)=stationCode r T H L := by
  unfold stationSource stationCode
  rw [each_view]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨t,v⟩ _
  simp only [view_cat,view_see,view_test,view_log,marks_view,view_store,zero_counted,
    view_if,ite_self,view_nil,break_view,counted,List.nil_append,List.append_nil,yProbe]
  <;> rfl

theorem station_calls {n i : Nat} {rs : List Layer} (r : Layer) (L : Calls)
    (u : Located a n (i+1) rs) :
    commits (view (stationSource r (a.count targets (i+1)) (a.count holes (i+1)) L))=
      cppStation r rs L := by
  rw [station_projection,station_raw,u.station]

-- Source y control: on the first K>T there is no m loop, no y++,
-- no spurious failure at cnt+1, and no further y examination.
theorem y_break (k T s y : Nat) (b : Nat → Scene) (tail : List Nat) (h : T<k+y) :
    untilBreak 275 "y<=cnt" (1+s) (yProbe k T) (fun z => marks (yDetails k T z)) b (y::tail)=
    test 275 [y,↑(1+s:Nat)] (decide (y≤1+s)) ++ marks (yDetails k T y) ++
    logAt (.test "y<=cnt" true::(yProbe k T y).1) ++ see 275 .jump [y] := by
  rw [untilBreak,if_neg (by simp [yProbe,h])]

#print axioms station_projection
#print axioms station_calls
#print axioms y_break
end P2775Temporal.Scan.FinalIntegration.LastCover
