import FinalIntegrationWeave
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- The fixed array is copied as nine *values*, including dead slots.
-- Missing input slots are never silently converted to zero.
def rowImage (r : Row) : Row :=
  ⟨r.sz,fun k => ((List.range 9).map r.v)[k]?.join⟩

def copiedRow (buf : Buf) : Micro → Option Row
  | .copy i => some (rowImage (buf i))
  | _ => none

theorem relocated_image (buf : Buf) (n d : Nat) :
    (relocate n d).filterMap (copiedRow buf)=(List.range n).map (fun i => rowImage (buf i)) := by
  have c (l : List Nat) : (l.map Micro.copy).filterMap (copiedRow buf)=
      l.map (fun i => rowImage (buf i)) := by
    induction l <;> simp_all [copiedRow]
  have r (l : List Nat) : (l.map Micro.destroy).filterMap (copiedRow buf)=[] := by
    induction l <;> simp_all [copiedRow]
  rw [relocate,List.filterMap_cons,List.filterMap_append,List.filterMap_append,clones,
    retire,c,r]
  simp [copiedRow]
#print axioms relocated_image

def MovedValues (v : Vec) (buf : Buf) :=
  let xs := (micro v (.push v.size)).filterMap (copiedRow buf)
  if v.size<v.cap then xs=[] else
    xs.length=v.size ∧
    ∀ i, i<v.size → ∃ row, xs[i]?=some row ∧ row.sz=(buf i).sz ∧
      ∀ k, k<9 → ∃ z, (buf i).v k=some z ∧ row.v k=some z

theorem row_values (v : Vec) (buf : Buf) (ok : ∀ i, Defined (buf i).v) : MovedValues v buf := by
  simp only [MovedValues,micro]
  split
  · rfl
  · simp only [List.filterMap_append,relocated_image,List.filterMap_cons,copiedRow,
      List.filterMap_nil,List.append_nil,List.length_map,List.length_range,true_and]
    intro i hi
    refine ⟨rowImage (buf i),?_,rfl,?_⟩
    · simp [List.getElem?_eq_getElem,hi]
    intro k hk
    obtain ⟨z,h⟩ := ok i k hk
    exact ⟨z,h,by simp [rowImage,List.getElem?_eq_getElem,hk,h]⟩
#print axioms row_values

-- Each new row is constructed after relocation and before .add.
def MoveCalls (a : ForwardTables) (K H j B : Nat) (rs : List Layer) (raw : Calls) (es : Log) :=
  ∀ l x r, raw=l++x::r →
    let xs := cppSaved B rs l
    let st := xs.foldl (storeAdd K H) blank
    let id := keyId K H (keyOf x.1)
    ∃ buf, let s := LiveRows.mk st.keys st.loc buf
           l.foldl (pushChecked zeroed K H (atGuard a j B)) (some (liveStart zeroed blank.loc))=some s ∧
           Writes zeroed K H xs st buf ∧
           (∀ i, Defined (buf i).v) ∧
           (cppGuard B rs x=true → st.loc id=none →
             let idx := st.keys.length
             let k := (keyOf x.1).1
             let y := (x.1.a,(cppPost x).2)
             let start := emptyRow zeroed
             (∃ p t, es=p++[.whereWrite id (some idx),.vector "rows" (.push idx),
                .calc "val+k+abs(b)" [x.2+k,x.1.b.natAbs,y.2],
                .add idx k start y (Phys.add start k y)]++t) ∧
             (∀ z, z<9 → start.v z=some (0,0)) ∧
             ∀ v : Vec, v.size=idx → MovedValues v buf)

theorem value_calls {K H j B rs raw es} (h : RowCalls a K H j B rs raw es) :
    MoveCalls a K H j B rs raw es := by
  intro l x r cut xs st id
  obtain ⟨buf,fold,wr,_,⟨left,right,eq⟩,_,_,_,yes⟩ := h.2 l x r cut
  have ok := initialized wr
  refine ⟨buf,fold,wr,ok,?_⟩
  intro guard fresh idx k y start
  refine ⟨?_,fun _ _ => rfl,fun v _ => row_values v _ ok⟩
  rw [if_pos guard] at yes
  rw [eq,yes.1]
  let t := x.1
  let z := t.need.toNat*(K+1)
  let off := (z+k)*(K+H+1)
  let p : Log := [.calc "id" [z,z+k,off,(off:Int)+t.b,id],.whereRead id none]
  refine ⟨left++(.arg "save" x::(gate a j B x).1)++p,right,?_⟩
  dsimp only [st,xs,id] at fresh
  simp only [TraceFinal.push,fresh,Option.getD_none,Option.isNone_none,
    if_true,List.append_assoc]
  rfl
#print axioms value_calls

def MovePart (a : ForwardTables) (n K H : Nat) (v : Part) :=
  let es := expand a zeroed n K H v
  match v with
  | .st i B r tail L => MoveCalls a K H i B tail (cppStation r tail L) es
  | .co i B _ cs tail L => MoveCalls a K H (i+cs.length-1) B tail (cppCorridor i n B cs tail L) es
  | _ => True

theorem value_parts (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {d : StageData} (md : d∈order j a zeroed) {v : Part} (mv : v∈segments j a d) :
    MovePart a T.vertices.length (a.count targets 1) (a.count holes 1) v := by
  have h := (all_parts j u d md v mv).1
  cases v with
  | stop | last => trivial
  | st | co => exact value_calls h
#print axioms value_parts

end P2775Temporal.Scan.FinalIntegration
