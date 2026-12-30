import TraceFinalCore
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

def push (init : Option Label) (K H : Nat) (s : LiveRows) (x : Item) :
    Run (Option LiveRows) :=
  let t := x.1
  let k := keyOf t
  let id := keyId K H k
  let old := s.loc id
  let j := old.getD s.keys.length
  let newRow : Log := if old.isNone then
    [.whereWrite id (some j),.vector "rows" (.push j)] else []
  let r := if old.isNone then emptyRow init else s.buf j
  let y := (t.a,(cppPost x).2)
  let stride := K+H+1
  let z := t.need.toNat*(K+1)
  let off := (z+k.1)*stride
  ([.calc "id" [z,z+k.1,off,(off:Int)+t.b,id],.whereRead id old] ++ newRow ++
    [.calc "val+k+abs(b)" [x.2+k.1,t.b.natAbs,y.2],.add j k.1 r y (Phys.add r k.1 y)],
    directPush init K H s (cppPost x))

def save (a : ForwardTables) (init : Option Label) (K H j B : Nat) (s : LiveRows)
    (x : Item) : Run (Option LiveRows) :=
  let g := gate a j B x
  pre (.arg "save" x::g.1) (if g.2 then push init K H s x else ([],some s))

theorem save_val (a : ForwardTables) (init : Option Label) (K H j B : Nat) (s : LiveRows)
    (x : Item) :
    (save a init K H j B s x).2=pushChecked init K H (atGuard a j B) (some s) x := by
  simp only [save,pre,gate_val,pushChecked,push_direct]
  split <;> rfl
#print axioms save_val

def saves (a : ForwardTables) (init : Option Label) (K H j B : Nat) :
    Calls → Option LiveRows → Run (Option LiveRows)
  | [],s => ([],s)
  | _::_,none => ([],none)
  | x::xs,some s =>
    let q := save a init K H j B s x
    pre q.1 (saves a init K H j B xs q.2)

theorem saves_val (a : ForwardTables) (init : Option Label) (K H j B : Nat) (xs : Calls)
    (s : Option LiveRows) :
    (saves a init K H j B xs s).2=xs.foldl (pushChecked init K H (atGuard a j B)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases s with
    | none =>
      have h : pushChecked init K H (atGuard a j B) none x=none := by
        unfold pushChecked; split <;> rfl
      rw [List.foldl_cons,h,← ih]
      cases xs <;> rfl
    | some s => rw [saves,List.foldl_cons]; simp only [pre,ih,save_val]
#print axioms saves_val

theorem prefix_state {a : ForwardTables} {init : Option Label} {K H j B : Nat}
    {rs : List Layer} {raw : Calls} (h : ActivePrefix init a K H j B rs raw) :
    let xs := cppSaved B rs raw
    let s := xs.foldl (storeAdd K H) blank
    ∃ w, (saves a init K H j B raw (some (liveStart init blank.loc))).2=
        some ⟨s.keys,s.loc,w⟩ ∧ Writes init K H xs s w ∧ Models w s ∧
        liveAdvance K H w 0 s.loc s.keys=some (switchRow xs,blank.loc) := by
  obtain ⟨w,e,wr,_,mo,_,out⟩ := h
  exact ⟨w,(saves_val ..).trans e,wr,mo,out⟩
#print axioms prefix_state

def emitOps (row n : Nat) (xs : Calls) : Log :=
  (List.range xs.length).flatMap (fun (i : Nat) =>
    [Op.calc "v[i]" [row,i],.vector "cur" (.push (n+i))]) ++ [.test "i<sz" false]

def drain (K H : Nat) (buf : Buf) : Nat → Nat → Locations → List RowKey →
    Run (Option (Calls × Locations))
  | _,_,loc,[] => ([],some ([],loc))
  | i,n,loc,k::ks =>
    let id := keyId K H k
    let z := fun h => if h=id then none else loc h
    pre [.whereWrite id none] <|
    match dump (buf i).v 0 (buf i).sz with
    | none => ([],none)
    | some l =>
      let xs := Phys.pack k l
      let q := drain K H buf (i+1) (n+xs.length) z ks
      (emitOps i n xs ++ q.1,q.2.map fun t => (xs++t.1,t.2))

theorem drain_val (K H : Nat) (buf : Buf) (i n : Nat) (loc : Locations) (ks : List RowKey) :
    (drain K H buf i n loc ks).2=liveAdvance K H buf i loc ks := by
  induction ks generalizing i n loc with
  | nil => rfl
  | cons k ks ih =>
    rw [drain,liveAdvance]
    cases dump (buf i).v 0 (buf i).sz with
    | none => rfl
    | some l =>
      simp only [pre,ih,Option.bind_eq_bind,Option.some_bind]
      cases liveAdvance K H buf (i+1) (fun h => if h=keyId K H k then none else loc h) ks <;> rfl
#print axioms drain_val

def advance (K H old : Nat) (s : LiveRows) : Run (Option (Calls × Locations)) :=
  let q := drain K H s.buf 0 0 s.loc s.keys
  ([.vector "cur" (.clear old),.vector "cur" (.reserveIf s.keys.length)] ++ q.1 ++
    [.vector "rows" (.clear s.keys.length)],q.2)

theorem advance_val (K H old : Nat) (s : LiveRows) :
    (advance K H old s).2=liveAdvance K H s.buf 0 s.loc s.keys := drain_val .. 
#print axioms advance_val

-- Parametric B interface. Capacity is carried over through clear and retry.
structure Caps where
  cur : Vec
  rows : Vec

def applyVec (s : Vec) : VecOp → Vec
  | .push _ => s.push
  | .clear _ => {s with size := 0}
  | .reserveIf n => {s with cap := max s.cap n}
  | .resize n => {s with size := n}
  | .make n => ⟨n,n,0⟩
  | .drop => ⟨0,0,0⟩
  | .sort _ => s

def capacity (s : Caps) : Op → Caps
  | .vector site op =>
    if site="cur" then {s with cur := applyVec s.cur op}
    else if site="rows" then {s with rows := applyVec s.rows op} else s
  | _ => s

theorem reserve_emit (s : Caps) (n k : Nat) :
    ([Op.vector "cur" (.clear s.cur.size),.vector "cur" (.reserveIf n)] ++
      (List.range k).map (fun i => Op.vector "cur" (.push i))).foldl capacity s =
      ⟨(Vec.mk 0 (max s.cur.cap n) s.cur.moved).batch k,s.rows⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.map_append,← List.append_assoc,List.foldl_append,ih]
    rfl
#print axioms reserve_emit

end P2775Temporal.Scan.TraceFinal
