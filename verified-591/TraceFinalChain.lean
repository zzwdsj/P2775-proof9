import TraceFinalStation
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

-- The miss loop stops before j. The cache is consulted only when enabled.
def walkOps : List Int → Nat → Int → Int → Log
  | [],_,_,_ => [.test "u<j" false]
  | d::ds,u,q,w =>
    let t := q+d
    [.test "u<j" true,.calc "q+=delta;w+=abs(q)" [u,q,d,t,w,t.natAbs,w+t.natAbs]] ++
      walkOps ds (u+1) t (w+t.natAbs)

def modeOps (i n T H : Nat) (cs : List Layer) (on : Bool) (c : FriendCache)
    (x : Request) (w : Int) : Log :=
  let t := x.1.1
  let g := x.2.toNat
  let r := cs.length
  let u := cppExit i cs t x.2
  let y := min t.a (r-1)
  let v := x.1.2+g*(cppFirst i cs-1)
  let b := v+t.l*(r-1)
  let p := b+y*t.a
  let cost := p-y*(y+1)/2
  let id := slot n cs x
  let old := if on then c id else -1
  let lim := min (r:Int) ((T:Int)-u.a-u.l-max 0 u.b)
  [.arg "corridor" x.1,.calc "give A B z" [g,u.a,u.b,y],
    .calc "cost" [g*(cppFirst i cs-1),v,t.l*(r-1),b,y*t.a,p,y+1,y*(y+1),y*(y+1)/2,cost],
    .calc "slot" [t.need.toNat+g,r+1,min t.a r,2*n+1,t.b,n,id],.test "cache.empty" (!on)] ++
  (if on then [.calc "cache.read" [id,old]] else []) ++
  [.test "w<0" (decide (old<0))] ++
  (if old<0 then walkOps (cppSteps i cs t x.2) i t.b 0 ++
    if on then [.calc "cache.write" [id,w]] else [] else []) ++
  [.calc "cost+=w" [cost,w,(cost:Int)+w],.read "tasks" (i+r) T,
    .calc "lim" [(T:Int)-u.a,(T:Int)-u.a-u.l,lim],.read "holes" (i+r) H,
    .test "supply failure" (decide (max 0 (-u.b)+u.need.toNat>(H:Int)))]

def ys (a : ForwardTables) (init : Option Label) (K H j B : Nat) :
    Nat → Calls → Option LiveRows → Run (Option LiveRows)
  | _,[],s => ([.test "y<=lim" false],s)
  | y,x::xs,s =>
    let g := gate a j B x
    let e : Log := [.test "y<=lim" true,.calc "val" [y,(y:Int)-1,(y:Int)*(y-1:Int),
      y*(y-1)/2,x.2]] ++ g.1
    if g.2 then
      let q := match s with
        | none => ([],none)
        | some r => save a init K H j B r x
      pre (e++q.1) (ys a init K H j B (y+1) xs q.2)
    else (e,s)

theorem ys_val (a : ForwardTables) (init : Option Label) (K H j B y : Nat) (xs : Calls)
    (s : Option LiveRows) :
    (ys a init K H j B y xs s).2=writeYs init K H (atGuard a j B) xs s := by
  induction xs generalizing s y with
  | nil => rfl
  | cons x xs ih =>
    rw [ys.eq_def,writeYs]
    simp only [gate_val]
    split
    · simp only [pre,ih]
      cases s with
      | some s => rw [save_val]
      | none =>
        have e : pushChecked init K H (atGuard a j B) none x=none := by
          unfold pushChecked; split <;> rfl
        rw [e]
    · rfl
#print axioms ys_val

def modes (a : ForwardTables) (init : Option Label) (K H i n j B T F : Nat) (on : Bool)
    (cs : List Layer) : FriendCache → List Request → Option LiveRows → Run (Option LiveRows)
  | _,[],s => ([],s)
  | c,x::xs,s =>
    let z := cppRead on i n cs x c
    let u := cppExit i cs x.1.1 x.2
    let q := if max 0 (-u.b)+u.need.toNat>(F:Int) then ([],s) else
      ys a init K H j B 0 (yAt i T F cs (x,z.1)) s
    pre (modeOps i n T F cs on c x z.1++q.1)
      (modes a init K H i n j B T F on cs z.2 xs q.2)

theorem modes_val (a : ForwardTables) (init : Option Label) (K H i n j B T F : Nat)
    (on : Bool) (cs : List Layer) (c : FriendCache) (xs : List Request) (s : Option LiveRows) :
    (modes a init K H i n j B T F on cs c xs s).2=
      streamModes init K H i n T F on cs (atGuard a j B) c xs s := by
  induction xs generalizing c s with
  | nil => rfl
  | cons x xs ih =>
    rw [modes,streamModes]
    simp only [pre,ih]
    split
    · rename_i h; simp only [yAt,h,if_true,writeYs]
    · rw [ys_val]
#print axioms modes_val

def firstOps : Nat → List Layer → Log
  | _,[] => [.test "first<=j" false]
  | i,r::rs => [.test "first<=j" true,.read "h[line]" i r.realHole.toNat] ++
    if r.realHole then [] else firstOps (i+1) rs

def chain (a : ForwardTables) (init : Option Label) (K H i n B : Nat)
    (cs : List Layer) (loc : Locations) (L : Calls) :=
  let j := i+cs.length-1
  let on := decide (8≤cs.length ∧ 64≤L.length)
  let len := 3*(cs.length+1)*(2*n+1)
  let e := firstOps i cs ++ (cs.map fun r => Op.read "h[line]" r.idx r.realHole.toNat) ++
    [.calc "sum stride" [cppSum cs,2*n+1],.test "r>=8" (decide (8≤cs.length))] ++
    (if 8≤cs.length then [.test "cur.size>=64" on] else []) ++
    (if on then [.vector "cache" (.make len)] else [])
  let q := modes a init K H i n j B (a.count targets (j+1)) (a.count holes (j+1))
    on cs (fun _ => -1) (cppQueries i cs L) (some (liveStart init loc))
  let z := bindRun q (advance K H L.length)
  (e++z.1++[Op.vector "cache" .drop],z.2)

theorem chain_val (a : ForwardTables) (init : Option Label) (K H i n B : Nat)
    (cs : List Layer) (loc : Locations) (L : Calls) :
    (chain a init K H i n B cs loc L).2=chainLive a init K H i n B cs loc L := by
  simp only [chain,next_val,modes_val,advance_val,chainLive,Option.bind_eq_bind]
#print axioms chain_val

end P2775Temporal.Scan.TraceFinal
