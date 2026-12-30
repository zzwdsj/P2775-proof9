import FinalIntegrationValueMove
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Ordered source records. Library calls and individual logged statements
-- use the same record type. Field lifetimes include initially empty fields.
inductive Record where
  | code (l : Log)
  | interval (e : Interval)
  | localAct (a : Act)
  | entryOpen (size base : Nat)
  | entryClose (size base : Nat)
  | birth (name : String) (n : Nat)
  | retireObj (name : String)
  | input (value : Nat)
  | loopTest (line : Nat) (value : Bool)
  | rootParent (p : Int)
  | eof

def eraseRec : Record → Log
  | .code l => l
  | .interval e => e.log
  | _ => []

def fromIntervals : Record → List Interval
  | .interval e => [e]
  | _ => []

def entriesFlow (j : Job T W) (a : ForwardTables) (B : Nat) :=
  let M := entryWidth j a
  let z := issue M ((entrySpans j a B).flatMap emitted) (fun _ => infCost)
  let base := j.adj.sideDepths W.holes W.robot
  [Record.code [.read "line" 1 (T.par W.robot),.read "tasks" 1 (a.count targets 1),
     .calc "H M init" [(base++[0]).length,M,6*M,6*M*M],.vector "init" (.make (6*M*M))],
   .entryOpen (6*M*M) base.length] ++
  (woven j a B).map Record.interval ++
  [.code (TraceFinal.sweep M z.2 (initStates M) 0).1,
   .code [.vector "p" .drop,.vector "base" .drop,.vector "init" .drop],
   .entryClose (6*M*M) base.length]

theorem entries_flow (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) :
    (entriesFlow j a B).flatMap eraseRec=(entries j.adj W.robot W.holes a B).1 ∧
    (entriesFlow j a B).flatMap fromIntervals=woven j a B := by
  let M := entryWidth j a
  have h := (schedule_eq M (entrySpans j a B) (fun _ => infCost)).2
  have e : (entrySpans j a B).flatMap emitted=
      direct (j.adj.sideDepths W.holes W.robot++[0]) M (a.count holes 1) B ++
        dispatch j.adj W.robot W.holes (atSeed j.adj W.robot W.holes a M B) []
          (TraceFinal.stages j.adj W.robot W.holes a) := by
    rw [(spans_eq j a B).1,sections,List.flatMap_cons,(event_sections ..).1,(dispatched j u ..).1]
    rfl
  have proj (l : List Interval) :
      (l.map Record.interval).flatMap eraseRec=l.flatMap Interval.log ∧
      (l.map Record.interval).flatMap fromIntervals=l := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons x l ih => simp [eraseRec,fromIntervals,ih.1,ih.2]
  rw [entriesFlow]
  simp only [List.flatMap_append,(proj ..).1,(proj ..).2,List.flatMap_cons,List.flatMap_nil,
    eraseRec,fromIntervals,List.nil_append,List.append_nil]
  change (woven j a B).flatMap Interval.log=_ at h
  rw [h,e]
  simp only [entries,List.append_assoc,M,entryWidth,and_true]
#print axioms entries_flow

def frontFlow (a : ForwardTables) (n K H : Nat) (v : Part) : List Record :=
  let l := expand a zeroed n K H v
  let cut := match v with
    | .stop => 0
    | .last r .. => 1+(prefixOps "p" r.side).length
    | .st _ _ r .. => 2+(prefixOps "p" r.side).length
    | .co i _ _ cs _ L =>
      3+(firstOps i cs).length+cs.length+2+(if 8≤cs.length then 1 else 0)+
        (if 8≤cs.length ∧ 64≤L.length then 1 else 0)
  let stop := match v with
    | .stop => 0
    | .last .. => l.length-1
    | .st .. => l.length
    | .co i B _ cs _ L => 3+(chain a zeroed K H i n B cs blank.loc L).1.length
  let acts := frontActs n v
  let mid := min cut stop
  [.code (l.take mid)] ++ ((acts.take (acts.length-1)).map Record.localAct) ++
  [.code ((l.drop mid).take (stop-mid))] ++ ((acts.drop (acts.length-1)).map Record.localAct) ++
  [.code ((l.drop mid).drop (stop-mid))]

def actRec : Record → List Act
  | .localAct e => [e]
  | _ => []

theorem front_flow (a : ForwardTables) (n K H : Nat) (v : Part) :
    let l := frontFlow a n K H v
    l.flatMap eraseRec=expand a zeroed n K H v ∧
    l.flatMap actRec=frontActs n v ∧ l.flatMap fromIntervals=[] := by
  have proj (l : List Act) : (l.map Record.localAct).flatMap eraseRec=[] ∧
      (l.map Record.localAct).flatMap actRec=l ∧ (l.map Record.localAct).flatMap fromIntervals=[] := by
    induction l with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons x l ih => simp [eraseRec,actRec,fromIntervals,ih.1,ih.2.1,ih.2.2]
  simp only [frontFlow,List.flatMap_append,(proj ..).1,(proj ..).2.1,(proj ..).2.2,
    List.flatMap_cons,List.flatMap_nil,eraseRec,actRec,fromIntervals,List.nil_append,
    List.append_nil,List.append_assoc,List.take_append_drop,and_self]
#print axioms front_flow

def roundFlow (j : Job T W) (a : ForwardTables) (d : StageData) :=
  let n := T.vertices.length
  let r := j.attempt d.1 d.2
  [Record.code [.tryRound d.1 d.2]] ++ entriesFlow j a d.2 ++
  (segments j a d).flatMap (frontFlow a n (a.count targets 1) (a.count holes 1)) ++
  [.code (exits r)] ++
  if bestCost r.2<infCost ∨ r.1=infCost then [] else [.code (retryOps n r.1)]

def driverFlow (j : Job T W) (a : ForwardTables) :=
  (order j a zeroed).flatMap (roundFlow j a)

theorem driver_flow (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    (driverFlow j a).flatMap eraseRec=flattenRounds (chunks j a zeroed (order j a zeroed)) ∧
    (driverFlow j a).flatMap fromIntervals=(order j a zeroed).flatMap (fun d => woven j a d.2) := by
  have none (n K H : Nat) (vs : List Part) :
      (vs.flatMap (frontFlow a n K H)).flatMap fromIntervals=[] := by
    induction vs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,List.flatMap_append,(front_flow ..).2.2,ih]; rfl
  have fwd (n K H : Nat) (vs : List Part) :
      (vs.flatMap (frontFlow a n K H)).flatMap eraseRec=vs.flatMap (expand a zeroed n K H) := by
    simp only [List.flatMap_assoc,(front_flow ..).1]
  simp only [driverFlow,flattenRounds,chunks,List.flatMap_assoc,List.flatMap_map,Function.comp_def]
  constructor <;> apply congrArg List.flatten <;> apply List.map_congr_left <;> intro d md
  · rw [order,(driver_cut j u zeroed).2] at md
    rw [(pass_projection j u zeroed md).1,roundFlow]
    split <;> simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,eraseRec,
      (entries_flow j u ..).1,fwd,List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
  · rw [roundFlow]
    split <;> simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,fromIntervals,
      (entries_flow j u ..).2,none,List.nil_append,List.append_nil]
#print axioms driver_flow

noncomputable def sourceBody (b : Board I W) : List Record :=
  let l := line I W
  let a := I.tables l W.holes
  if f : W.holes W.robot=true then
    [Record.rootParent (-1),.code (firstLog I W)] ++
      if l.all W.holes then [] else
      if ne : W.robot≠I.t then [.code (setup I l W.holes)] ++ driverFlow (b.job f ne) a
      else []
  else [.code [.read "h[s]" W.robot 0]]

theorem source_body (b : Board I W) {es v out} (run : Executes b zeroed es v out)
    (ra : RunAudit b es v out) :
    (sourceBody b).flatMap eraseRec=(solve b zeroed).1 ∧
    (sourceBody b).flatMap fromIntervals=
      if f : W.holes W.robot=true then
        if (line I W).all W.holes then [] else
        if ne : W.robot≠I.t then
          let j := b.job f ne
          let a := I.tables (line I W) W.holes
          (order j a zeroed).flatMap (fun d => woven j a d.2)
        else []
      else [] := by
  have br := branch_eq b run
  have e := run.2.1
  simp only [RunAudit] at ra
  simp only [Branch] at br
  simp only [sourceBody]
  split
  · rename_i f
    rw [dif_pos f] at br ra
    split
    · rename_i h
      rw [if_pos h] at br
      have eq := List.append_cancel_right (e.symm.trans br.1)
      simp [eraseRec,fromIntervals,eq]
    · rename_i h
      rw [if_neg h] at ra
      obtain ⟨ne,eq,_⟩ := ra.2.2
      rw [dif_pos ne]
      have u := I.located b.start (I.path_spec b.start) W.holes
      have he := driver_flow (a:=I.tables (line I W) W.holes) (b.job f ne) u
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,eraseRec,fromIntervals,
        List.nil_append,List.append_nil,he.1,he.2,eq,dif_pos ne,List.append_assoc,and_self]
  · rename_i f
    rw [dif_neg f] at br
    have eq := congrArg (List.dropLast) (e.symm.trans br.1)
    simp only [List.dropLast_concat] at eq
    exact ⟨eq.symm,rfl⟩
#print axioms source_body

end P2775Temporal.Scan.FinalIntegration
