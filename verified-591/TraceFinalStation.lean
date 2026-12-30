import TraceFinalRows
import TraceFinalGrid
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

def interpret (a : ForwardTables) (init : Option Label) (K H j B : Nat) :
    Code → Option LiveRows → Run (Option LiveRows)
  | [],s => ([],s)
  | .note e::xs,s => pre [e] (interpret a init K H j B xs s)
  | .store x::xs,s =>
    let q := match s with
      | none => ([],none)
      | some r => save a init K H j B r x
    pre q.1 (interpret a init K H j B xs q.2)

theorem interpret_val (a : ForwardTables) (init : Option Label) (K H j B : Nat)
    (xs : Code) (s : Option LiveRows) :
    (interpret a init K H j B xs s).2=
      (commits xs).foldl (pushChecked init K H (atGuard a j B)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | note e => exact ih s
    | store x =>
      have h : commits (.store x::xs)=x::commits xs := rfl
      rw [interpret.eq_def,h,List.foldl_cons]
      simp only [pre,ih]
      cases s with
      | some s => rw [save_val]
      | none =>
        have e : pushChecked init K H (atGuard a j B) none x=none := by
          unfold pushChecked; split <;> rfl
        rw [e]
#print axioms interpret_val

def stationCode (r : Layer) (T H : Nat) (L : Calls) : Code :=
  L.flatMap fun (t,v) =>
  notes [.arg "station" (t,v),.calc "center" [r.realHole.toNat,r.idx,t.need.toNat]] ++
  (List.range (t.need.toNat+1)).flatMap fun d =>
    let av := (H:Int)-(t.need.toNat-d:Nat)
    let z0 : Pick := ⟨d,0,0,0,0⟩
    notes [.calc "give dc ds N" [d,dc r z0,ds r z0,t.need.toNat-d],
      .read "holes" (r.idx+1) H,.calc "available" [av],.read "tasks" (r.idx+1) T,
      .test "available<0" (decide (av<0))] ++
    if av<0 then [] else
      let v0 := v+d*(r.idx-1)
      notes [.calc "v0 own" [d*(r.idx-1),v0,own r t z0]] ++
      (List.range (r.canStop+1)).flatMap fun s =>
      (List.range (min t.a (1+s)+1)).flatMap fun x =>
        let z : Pick := ⟨d,0,s,x,0⟩
        let b0 := t.b+own r t z-(1+(s:Int))+x
        let lo := max 0 (-av-b0)
        let k := t.a+t.l-x
        notes [.calc "stop cnt x a1 k0 b0 minm" [s,1+s,x,t.a-x,s*t.l,t.a-x+s*t.l,k,b0,lo]] ++
        loop "y<=cnt" (fun (y : Nat) =>
          ([.calc "K" [k,y,k+y],.test "K>T" (decide (k+y>T))],decide (k+y≤T))) (fun (y : Nat) =>
          let hi := min ((r.side.length:Int)-ds r z) ((T:Int)-(k+y:Nat)-b0)
          let extra := s*3+(if y=2 then 1 else 0)
          let dis := if s≠0 ∧ x<1+s then 2 else 0
          notes [.calc "maxm extra dis" [hi,extra,dis]] ++
          (List.range' lo.toNat (hi+1-lo).toNat).flatMap (fun m =>
            let q := m+ds r z
            let w := (cppPrefix r.side)[q]?.getD 0
            notes [.test "m<=maxm" true,.read "p" q w,.calc "fee" [v0+w,v0+w+extra,if m>0 then dis else 0]] ++
              [.store (cppStationArg r t v ⟨d,m,s,x,y⟩)] ) ++
          notes [.test "m<=maxm" false]) (List.range (1+s+1))

theorem singles {α β : Type} (xs : List α) (f : α → β) :
    (xs.flatMap fun x => [f x])=xs.map f := by
  induction xs <;> simp_all
#print axioms singles

theorem station_raw (r : Layer) (T H : Nat) (L : Calls) :
    commits (stationCode r T H L)=stationAt r T H L := by
  have one (x : Item) : commits [.store x]=[x] := rfl
  simp only [stationCode,stationAt,commits_many,commits_app,notes_nil,
    List.nil_append,List.append_nil,loop_val,one,singles,List.map_flatMap,List.map_map,
    Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨t,v⟩ _
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro d _
  split <;> simp only [commits_app,notes_nil,List.nil_append,commits_many,loop_val,
    List.append_nil,one,singles,List.map_flatMap,List.map_map,Function.comp_def,
    List.map_nil] <;> rfl
#print axioms station_raw

def station (a : ForwardTables) (init : Option Label) (K H i B : Nat) (r : Layer)
    (loc : Locations) (L : Calls) :=
  let raw := stationCode r (a.count targets (i+1)) (a.count holes (i+1)) L
  pre (prefixOps "p" r.side) (bindRun
    (interpret a init K H i B raw (some (liveStart init loc))) (advance K H L.length))

theorem station_val (a : ForwardTables) (init : Option Label) (K H i B : Nat) (r : Layer)
    (loc : Locations) (L : Calls) :
    (station a init K H i B r loc L).2=stationLive a init K H i B r loc L := by
  simp only [station,pre,next_val,interpret_val,station_raw,advance_val,stationLive,
    liveSegment,Option.bind_eq_bind]
#print axioms station_val

def terminalOne (r : Layer) (B ans : Nat) (t : EntryState) (v : Nat) : Run (List Nat) :=
  let h : Log := [.arg "terminal" (t,v),.test "l!=0" (decide (t.l≠0))] ++
    if t.l≠0 then [] else [.test "a>1" (decide (t.a>1))]
  if t.l≠0 ∨ t.a>1 then (h,[]) else
    let give := t.need.toNat
    let z : Pick := ⟨give,0,0,t.a,0⟩
    let m := 1-(t.a:Int)-t.b-own r t z
    let es := h++[.calc "give dc ds own m" [give,dc r z,ds r z,own r t z,m],
      .test "m>=0" (decide (0≤m))]++
      if 0≤m then [.test "m+ds<=C" (decide (m+ds r z≤(r.side.length:Int)))] else []
    if 0≤m ∧ m+ds r z≤(r.side.length:Int) then
      let k := m.toNat+ds r z
      let w := (cppPrefix r.side)[k]?.getD 0
      let val := v+w+give*(r.idx-1)
      let e := es++[.read "p" k w,.calc "v+p+give*(i-1)" [v+w,give*(r.idx-1),val],
        .test "val<=budget" (decide (val≤B))]
      if val≤B then (e++[.calc "answer" [ans,min ans val]],[val]) else (e,[])
    else (es,[])

theorem terminal_one (r : Layer) (B ans : Nat) (t : EntryState) (v : Nat) :
    (terminalOne r B ans t v).2=cppTerminalOne r B t v := by
  simp only [terminalOne,cppTerminalOne]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
#print axioms terminal_one

def terminal (r : Layer) (B : Nat) : Nat → Calls → Run (List Nat)
  | _,[] => ([],[])
  | ans,(t,v)::xs =>
    let q := terminalOne r B ans t v
    let z := terminal r B (q.2.foldl min ans) xs
    (q.1++z.1,q.2++z.2)

theorem terminal_val (r : Layer) (B ans : Nat) (L : Calls) :
    (terminal r B ans L).2=cppTerminal r B L := by
  induction L generalizing ans with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨t,v⟩
    rw [terminal]
    simp only [terminal_one,ih,cppTerminal,List.flatMap_cons]
#print axioms terminal_val

end P2775Temporal.Scan.TraceFinal
