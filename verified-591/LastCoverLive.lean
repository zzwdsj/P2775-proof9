import LastCoverStation
import LastCoverRow
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def lowerArgs (a : ForwardTables) (j : Nat) (t : EntryState) : List Obs :=
  let k := t.a+t.l
  [check 118 [t.b,0] (decide (0≤t.b))] ++
  if 0≤t.b then
    [⟨118,.arithmetic,[k,t.b,(k:Int)+t.b]⟩,
     ⟨118,.fetch,[0,j,k+t.b.toNat,(LBCell.task j (k+t.b.toNat)).get a]⟩]
  else
    let u := (LBCell.task j k).get a
    let v := (LBCell.hole j (-t.b).toNat).get a
    [⟨118,.fetch,[0,j,k,u]⟩,⟨118,.arithmetic,[t.b,-t.b]⟩,
     ⟨118,.fetch,[1,j,-t.b,v]⟩,⟨118,.arithmetic,[u,v,u+v]⟩]

def gateArgs (i : Fin 429) (a : ForwardTables) (j B : Nat) (x : Item) : List Obs :=
  [check i [B,infCost] (decide (B<infCost))] ++
  if B<infCost then
    let u := a.read j x.1
    lowerArgs a j x.1 ++ [⟨i,.arithmetic,[x.2,u,x.2+u]⟩,
      check i [x.2+u,B] (decide (x.2+u>B))]
  else []

theorem guard_skip (i a j B x) (h : infCost≤B) :
    gateArgs i a j B x=[check i [B,infCost] false] ∧
    gate a j B x=([.test "budget<INF" false],true) := by
  simp [gateArgs,gate,Nat.not_lt.mpr h]

def idArgs (K H : Nat) (k : RowKey) : List Obs :=
  let z := k.2.2.toNat*(K+1)
  let w := (z+k.1)*(K+H+1)
  [⟨115,.arithmetic,[k.2.2.toNat,K,K+1,z,k.1,z+k.1,K+H+1,w,k.2.1,
    (w:Int)+k.2.1,H,(w:Int)+k.2.1+H]⟩]

def pushSrc (K H : Nat) (s : LiveRows) (x : Item) : Reel :=
  let t := x.1
  let k := keyOf t
  let id := keyId K H k
  let old := s.loc id
  let j := old.getD s.keys.length
  let r := if old.isNone then emptyRow zeroed else s.buf j
  let y := (t.a,(cppPost x).2)
  let z := t.need.toNat*(K+1)
  let off := (z+k.1)*(K+H+1)
  let pos : Int := (old.map Int.ofNat).getD (-1)
  marks (idArgs K H k) ++ see 122 .fetch [id,pos] ++
  keep [.calc "id" [z,z+k.1,off,(off:Int)+t.b,id],.whereRead id old] ++
  test 123 [pos,-1] old.isNone ++
  (if old.isNone then
    see 124 .store [id,s.keys.length] ++ see 125 .call [k.1,k.2.1,k.2.2.toNat] ++
    see 47 .enter [k.1,k.2.1,k.2.2.toNat,0] ++
    marks ((List.range 9).map fun (h : Nat) => ⟨42,.store,[j,h,0,0]⟩) ++
    keep [.whereWrite id (some j),.vector "rows" (.push j)] else []) ++
  see 127 .call [j,t.a,x.2,k.1,x.2+k.1,t.b,t.b.natAbs,y.2,0] ++
  keep [.calc "val+k+abs(b)" [x.2+k.1,t.b.natAbs,y.2]] ++
  marks (rowSrc r k.1 y).1 ++ keep [.add j k.1 r y (rowSrc r k.1 y).2]

@[simp] theorem push_view (K H s x) :
    view (pushSrc K H s x)=(TraceFinal.push zeroed K H s x).1 := by
  simp only [pushSrc,TraceFinal.push,view_cat,view_test,view_see,marks_view,view_keep,view_if,
    view_nil,List.nil_append,List.append_nil,row_value,List.append_assoc,List.cons_append]

def saveSrc (a : ForwardTables) (K H j B : Nat) (x : Item) : Option LiveRows → Reel
  | none => []
  | some s =>
    let g := gate a j B x
    keep [.arg "save" x] ++ marks (gateArgs 121 a j B x) ++ keep g.1 ++
    if g.2 then pushSrc K H s x else see 121 .jump []

@[simp] theorem save_view (a K H j B x s) :
    view (saveSrc a K H j B x s)=(maybeSave a zeroed K H j B x s).1 := by
  cases s with
  | none => rfl
  | some s =>
    simp only [saveSrc,maybeSave,TraceFinal.save,pre,view_cat,view_if,view_keep,marks_view,
      view_see,push_view,List.append_nil,List.cons_append,List.nil_append]
    split <;> rfl

-- Execute stores against the state at that occurrence, never the final buffer.
def execute (a : ForwardTables) (K H j B : Nat) :
    Scene → Option LiveRows → Reel × Option LiveRows
  | [],s => ([],s)
  | .inl e::xs,s =>
    let q := execute a K H j B xs s
    (.inl e::q.1,q.2)
  | .inr (.note o)::xs,s =>
    let q := execute a K H j B xs s
    (.inr o::q.1,q.2)
  | .inr (.store x)::xs,s =>
    let q := execute a K H j B xs (maybeSave a zeroed K H j B x s).2
    (saveSrc a K H j B x s++q.1,q.2)

theorem execute_view (a K H j B) (xs : Scene) (s : Option LiveRows) :
    let q := execute a K H j B xs s
    (view q.1,q.2)=interpret a zeroed K H j B (view xs) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | inl e => exact ih s
    | inr inst =>
      cases inst with
      | note o =>
        change (o::view (execute a K H j B xs s).1,(execute a K H j B xs s).2)=
          interpret a zeroed K H j B (.note o::view xs) s
        rw [interpret,← ih s]; rfl
      | store x =>
        change (view (saveSrc a K H j B x s++_),_)=
          interpret a zeroed K H j B (.store x::view xs) s
        rw [view_cat,save_view]
        cases s <;> rw [interpret] <;> simp only [maybeSave,pre] <;> rw [← ih] <;> rfl

theorem execute_cut (a K H j B) (p q : Scene) (s : Option LiveRows) :
    let z := execute a K H j B p s
    let u := execute a K H j B q z.2
    execute a K H j B (p++q) s=(z.1++u.1,u.2) := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    cases e with
    | inl o => simp only [List.cons_append,execute,ih]
    | inr i => cases i <;> simp only [List.cons_append,execute,ih,List.append_assoc]

theorem store_cut (a K H j B) (p q : Scene) (x : Item) (s : Option LiveRows) :
    let z := execute a K H j B p s
    z.2=(commits (view p)).foldl (pushChecked zeroed K H (atGuard a j B)) s ∧
    (execute a K H j B (p++storeAt x++q) s).1=
      z.1++saveSrc a K H j B x z.2++
        (execute a K H j B q (maybeSave a zeroed K H j B x z.2).2).1 := by
  intro z
  constructor
  · exact (congrArg Prod.snd (execute_view a K H j B p s)).trans (interpret_val ..)
  · rw [List.append_assoc,execute_cut]
    simp only [storeAt,List.cons_append,List.nil_append,execute,List.append_assoc,z]

#print axioms guard_skip
#print axioms push_view
#print axioms save_view
#print axioms execute_view
#print axioms execute_cut
#print axioms store_cut
end P2775Temporal.Scan.FinalIntegration.LastCover
