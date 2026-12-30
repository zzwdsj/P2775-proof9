import TraceFinalChain
import TraceFinalRear
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

def scanScores (a : ForwardTables) (j : Nat) (limit : Option Nat) : Calls → Nat → Nat → Log
  | [],_,_ => [.test "score.range" false]
  | x::xs,i,c =>
    let k := x.1.a+x.1.l
    let w := x.2+a.read j x.1
    let e : Log := [.arg "cur[i]" x,.calc "k" [i,k],probeLB a j x.1,
      .calc "score" [w,(w:Int)-k,x.1.b.natAbs,scoreAt a j x]]
    match limit with
    | none => e ++ [.calc "best" [c,min c (scoreAt a j x)]] ++
      scanScores a j none xs (i+1) (min c (scoreAt a j x))
    | some C =>
      if scoreAt a j x≤C then e++[.calc "cur[c++]=cur[i]" [c,i]]++
        scanScores a j limit xs (i+1) (c+1)
      else e++[.test "score<=budget" false]++scanScores a j limit xs (i+1) c

def condition : List (String × Bool) → Log
  | [] => []
  | (s,b)::xs => .test s b::(if b then condition xs else [])

def limitOps (a : ForwardTables) (i n : Nat) (p : Trials) (cs : List Layer)
    (cur : Calls) (B : Nat) : Log :=
  let j := i+cs.length-1
  let basic := condition [("n>=80",decide (80≤n)),("i==1",decide (i=1)),
    ("j>=n/8",decide (j≥n/8)),("!cur.empty",!cur.isEmpty)]
  if 80≤n ∧ i=1 ∧ j≥n/8 ∧ ¬cur.isEmpty=true then
    let lo := condition [("lowTry<2",decide (p.low<2)),("budget==24*n",decide (B=24*n))]
    let e := basic++lo++if p.low<2 ∧ B=24*n then [] else
      condition [("highTry<3",decide (p.high<3)),("budget==INF",decide (B=infCost))]
    if (p.low<2 ∧ B=24*n) ∨ (p.high<3 ∧ B=infCost) then
      let best := cur.foldl (fun b x => min b (scoreAt a j x)) infCost
      let t := if B=infCost then p.high else p.low
      let de := if t=0 then n else if t=1 then 3*n/2 else 3*n
      let floor := if B=infCost then max (24*n+1) (p.lastHigh+n/2) else max (6*n+1) (p.lastLow+n/2)
      let bound := cppTrialBound n B p best
      e ++ scanScores a j none cur 0 infCost ++
        [.calc "trial delta floor best+delta bound budget-n/2" [t,de,floor,best+de,bound,
          (B:Int)-(n/2:Nat)],.test "shrink" (decide (bound<B-n/2))]
    else e
  else basic

def forward (a : ForwardTables) (init : Option Label) (n K H i : Nat)
    (p : Trials) {rs : List Layer} (q : LoopPlan rs) (L : Calls) (B : Nat)
    (loc : Locations) : Run (Option RoundEnd) :=
  if L.isEmpty then ([.test "cur.empty" true],some ⟨((B,[]),p),loc,[]⟩) else
  match q with
  | .last (r:=r) _ =>
    let z := terminal r B infCost L
    ([.test "i==D" true]++prefixOps "p" r.side++z.1++
      [.vector "cur" (.clear L.length),.vector "p" .drop,.test "i<=D" false],
      some ⟨((B,z.2),p),loc,[]⟩)
  | .station (r:=r) _ _ t =>
    pre [.test "i==D" false,.test "side.size" true] <|
    bindRun (station a init K H i B r loc L) fun z =>
      pre [.vector "p" .drop] (forward a init n K H (i+1) p t z.1 B z.2)
  | .chain (cs:=cs) (rs:=tail) _ _ _ t =>
    let seg := cppSpan (cs++tail)
    let j := i+seg.length-1
    pre [.test "i==D" false,.test "side.size" false,.calc "corridor" [i,j]] <|
    bindRun (chain a init K H i n B seg loc L) fun z =>
      let C := limitAt a i n p seg z.1 B
      pre (limitOps a i n p seg z.1 B) <|
      if C<B then
        let cur := trimLive a j C [] [] z.1
        pre ([.calc "budget" [C]]++scanScores a j (some C) z.1 0 0++
          [.vector "cur" (.resize cur.length)])
          (forward a init n K H (i+seg.length) (updateTrials p B C) t cur C z.2)
      else forward a init n K H (i+seg.length) p t z.1 B z.2

theorem forward_val (a : ForwardTables) (init : Option Label) (n K H i : Nat)
    (p : Trials) {rs : List Layer} (q : LoopPlan rs) (L : Calls) (B : Nat) (loc : Locations) :
    (forward a init n K H i p q L B loc).2=q.liveRun a init n K H i p L B loc := by
  induction q generalizing i p L B loc with
  | last =>
    rw [forward,LoopPlan.liveRun]
    split <;> simp only [terminal_val]
  | station _ _ t ih =>
    rw [forward,LoopPlan.liveRun]
    split
    · rfl
    simp only [pre,next_val,station_val,ih,Option.bind_eq_bind]
  | chain _ _ _ t ih =>
    rw [forward,LoopPlan.liveRun]
    split
    · rfl
    simp only [pre,next_val,chain_val,Option.bind_eq_bind]
    apply congrArg (Option.bind _)
    funext z
    split <;> exact ih .. 
#print axioms forward_val

variable {T : RootedTree} {W : World}
def round (j : Job T W) (a : ForwardTables) (init : Option Label)
    (p : Trials) (B : Nat) (loc : Locations) (cur : Calls) :=
  let e := entries j.adj W.robot W.holes a B
  pre (.tryRound p B::e.1) (forward a init a.n (a.count targets 1) (a.count holes 1)
    1 p (treePlan j.va j.vs j.ns) (cur++e.2) B loc)

theorem round_val (j : Job T W) (a : ForwardTables) (init : Option Label)
    (p : Trials) (B : Nat) (loc : Locations) (cur : Calls) :
    (round j a init p B loc cur).2=j.fullRound a init p B loc cur := by
  simp only [round,pre,forward_val,entries_val,Job.fullRound]
#print axioms round_val

def retryOps (n B : Nat) : Log :=
  [.test "budget==n" (decide (B=n))] ++
  (if B=n then [] else [.test "budget==6*n" (decide (B=6*n))] ++
    if B=6*n then [] else [.test "budget<24*n" (decide (B<24*n))]) ++
  [.calc "retry" [retryBudget n B]]

def play (j : Job T W) (a : ForwardTables) (init : Option Label) :
    Nat → Trials → Nat → Locations → Calls → Run (Option (Nat × Option Nat))
  | 0,_,_,_,_ => ([],none)
  | fuel+1,p,B,loc,cur =>
    bindRun (round j a init p B loc cur) fun z =>
      let r := z.result.1
      let e : Log := [.test "answer<INF" (decide (bestCost r.2<infCost))] ++
        if bestCost r.2<infCost then [] else [.test "budget==INF" (decide (r.1=infCost))]
      if bestCost r.2<infCost ∨ r.1=infCost then
        (e,some (1,resultOf a.D r.2))
      else
        let q := play j a init fuel z.result.2 (retryBudget a.n r.1) z.loc z.cur
        (e++retryOps a.n r.1++q.1,q.2.map fun nx => (nx.1+1,nx.2))

theorem play_val (j : Job T W) (a : ForwardTables) (init : Option Label)
    (fuel : Nat) (p : Trials) (B : Nat) (loc : Locations) (cur : Calls) :
    (play j a init fuel p B loc cur).2=j.strictPlay a init fuel p B loc cur := by
  induction fuel generalizing p B loc cur with
  | zero => rfl
  | succ k ih =>
    rw [play,Job.strictPlay]
    simp only [next_val,round_val,Option.bind_eq_bind]
    apply congrArg (Option.bind _)
    funext z
    split
    · rfl
    simp only [ih]
    cases j.strictPlay a init k z.result.2 (retryBudget a.n z.result.1.1) z.loc z.cur <;> rfl
#print axioms play_val

end P2775Temporal.Scan.TraceFinal
