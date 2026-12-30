import MainCppSave
import CacheLoop
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {r : Layer} {rs : List Layer} {t : EntryState}

theorem cpp_flat_if {α β : Type} (l : List α) (p : α → Bool) (g : α → List β) :
    (l.filter p).flatMap g=l.flatMap (fun x => if p x then g x else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e,ih]
#print axioms cpp_flat_if

def cppAvail (rs : List Layer) (t : EntryState) (d : Nat) :=
  ((rs.map holes).sum:Int)-(t.need.toNat-d:Nat)

def cppMs (r : Layer) (rs : List Layer) (t : EntryState) (d s x y : Nat) :=
  let z : Pick := ⟨d,0,s,x,y⟩
  let b0 := t.b+own r t z-(1+(s:Int))+x
  let lo := max 0 (-cppAvail rs t d-b0)
  let hi := min ((r.side.length:Int)-ds r z)
    (((rs.map targets).sum:Int)-(t.a+t.l-x+y:Nat)-b0)
  List.range' lo.toNat (hi+1-lo).toNat

def cppYs (r : Layer) (rs : List Layer) (t : EntryState) (d s x : Nat) :=
  ((List.range (1+s+1)).takeWhile (fun y => decide (t.a+t.l-x+y≤(rs.map targets).sum))).flatMap
    fun y => (cppMs r rs t d s x y).map fun m => Pick.mk d m s x y

theorem cpp_ys (d s x : Nat) (av : 0≤cppAvail rs t d) :
    cppYs r rs t d s x=(List.range (1+s+1)).flatMap fun y =>
      (mValues r rs t d s x y).map fun m => Pick.mk d m s x y := by
  unfold cppYs
  rw [break_filter (List.pairwise_lt_range.imp Nat.le_of_lt) (by
    intro a _ b _ le h; simp only [decide_eq_true_eq] at h ⊢; omega),cpp_flat_if]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro y _
  have e (a : Int) : a-(1+(s:Int))=a-1-s := by omega
  unfold cppAvail at av
  simp only [decide_eq_true_eq,mValues,cppMs,cppAvail,e]
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega),List.map_nil]
#print axioms cpp_ys

def cppPicks (r : Layer) (rs : List Layer) (t : EntryState) :=
  (List.range (t.need.toNat+1)).flatMap fun d =>
    if cppAvail rs t d<0 then [] else
    (List.range (r.canStop+1)).flatMap fun s =>
      (List.range (min t.a (1+s)+1)).flatMap (cppYs r rs t d s)

theorem cpp_picks (r : Layer) (rs : List Layer) (t : EntryState) :
    cppPicks r rs t=picks r rs t := by
  unfold cppPicks picks
  apply congrArg List.flatten
  apply List.map_congr_left
  intro d _
  split
  · rename_i neg
    unfold cppAvail at neg
    simp [mValues,show ¬0≤((rs.map holes).sum:Int)-(t.need.toNat-d:Nat) by omega]
  · rename_i ge
    have e := cpp_ys (r:=r) d (rs:=rs) (t:=t)
    have q : ∀ s x, cppYs r rs t d s x=(List.range (1+s+1)).flatMap fun y =>
        (mValues r rs t d s x y).map fun m => Pick.mk d m s x y :=
      fun s x => e s x (by omega)
    exact congrArg (List.flatMap · (List.range (r.canStop+1))) (by
      funext s; exact congrArg (List.flatMap · _) (funext (q s)))
#print axioms cpp_picks
end Scan
end P2775Temporal
