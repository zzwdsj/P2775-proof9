import CorridorCppCache
import MainCppSave
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {i n B : Nat} {cs rs : List Layer} {L : Calls}

theorem cpp_tri (a z : Nat) (le : z≤a) : z*(z+1)/2≤z*a := by
  by_cases h : z=0
  · simp [h]
  have m := Nat.mul_le_mul_left z (show z+1≤a*2 by omega)
  rw [← Nat.mul_assoc] at m
  omega
#print axioms cpp_tri

-- At y=0 the signed second factor is -1, but the product is still zero.
theorem cpp_release (y : Nat) :
    (y:Int)*(y-1)/2=↑(y*(y-1)/2 : Nat) := by
  cases y with
  | zero => simp
  | succ y => simp; rw [← Int.natCast_succ,← Int.natCast_mul]; omega
#print axioms cpp_release

def cppVal (i : Nat) (cs : List Layer) (x : Request) (w y : Nat) :=
  let t := x.1.1
  let z := min t.a (cs.length-1)
  let cost := x.1.2+x.2.toNat*(cppFirst i cs-1)+t.l*(cs.length-1)+z*t.a-z*(z+1)/2
  cost+w+y*(y-1)/2

theorem cpp_val (o : Consecutive i cs) (x : Request) (m : Mode x.2 x.1.1 cs) (w y : Nat) :
    cppVal i cs x w y=x.1.2+cachedFee cs x w y := by
  have h := cpp_tri x.1.1.a (min x.1.1.a (cs.length-1)) (Nat.min_le_left _ _)
  simp only [cppVal,cachedFee,(cpp_give o m).2]
  omega
#print axioms cpp_val

def cppY (i B : Nat) (cs rs : List Layer) (e : CppEvent) : Calls :=
  let x := e.1
  let u := cppExit i cs x.1.1 x.2
  let lim := min (cs.length:Int) (((rs.map targets).sum:Int)-u.a-u.l-max 0 u.b)
  if max 0 (-u.b)+u.need.toNat>((rs.map holes).sum:Int) then [] else
    ((List.range (lim+1).toNat).map fun y =>
      cppArgs u.a (u.a+u.l+y) u.b u.need (cppVal i cs x e.2.toNat y)).takeWhile (cppGuard B rs)

theorem cpp_y_raw (pos : 0<i) (o : Consecutive i cs) (x : Request)
    (m : Mode x.2 x.1.1 cs) (w : Nat) :
    let u := (sweep x.2 x.1.1 cs).1
    cppY i B cs rs (x,↑w)=
      ((yValues u cs.length rs).map fun y =>
        (lockMore u y,x.1.2+cachedFee cs x w y)).takeWhile (cppGuard B rs) := by
  have arg (v : EntryState) (y c : Nat) :
      cppArgs v.a (v.a+v.l+y) v.b v.need c=(lockMore v y,c) := by
    simp [cppArgs,lockMore,show v.a+v.l+y-v.a=v.l+y by omega]
  simp only [cppY,cpp_exit pos o m,Int.toNat_ofNat,arg,cpp_val o x m,yValues,gt_iff_lt]
  split
  · rw [if_neg (by omega)]
    rfl
  · rw [if_pos (by omega)]
#print axioms cpp_y_raw

theorem cpp_y_saved (pos : 0<i) (o : Consecutive i cs) (x : Request)
    (m : Mode x.2 x.1.1 cs) (w : Nat) (bud : B≤infCost) :
    cppSaved B rs (cppY i B cs rs (x,↑w))=emitY B cs rs x w := by
  rw [cpp_y_raw pos o x m,cpp_saved_break,List.takeWhile_map,List.map_map]
  simp only [Function.comp_def,cpp_guard bud,cpp_post,emitY]
#print axioms cpp_y_saved

def cppCorridor (i n B : Nat) (cs rs : List Layer) (L : Calls) : Calls :=
  (cppBatch i n cs L).1.flatMap (cppY i B cs rs)

theorem cpp_corridor (pos : 0<i) (o : Consecutive i cs) (hi : n<1000) (le : cs.length≤n)
    (flow : FlowBound n L) (plain : ∀ r∈cs, Plain r) (ne : cs≠[]) (bud : B≤infCost) :
    cppSaved B rs (cppCorridor i n B cs rs L)=chainCalls L B cs rs := by
  rw [cppCorridor,(cpp_batch pos o hi le flow).1,List.flatMap_map,cpp_saved_flat,
    ← cached_calls flow plain ne,cachedCalls,cache_loop _ cold_ok _ (fun x m => (requests_ok flow x m).1)]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x m
  exact cpp_y_saved pos o x (requests_ok flow x m).1.2 _ bud
#print axioms cpp_corridor
end Scan
end P2775Temporal
