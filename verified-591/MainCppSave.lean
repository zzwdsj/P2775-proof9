import LowerFill
import CallLists
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

-- A call carries the pre-cut price. The call site supplies i via its suffix.
-- Only the accepted calls are forwarded to the row implementation.
def cppArgs (a k : Nat) (b : Int) (need : Bool) (v : Nat) : EntryState × Nat :=
  (⟨a,k-a,b,need⟩,v)

def cppGuard (B : Nat) (rs : List Layer) (x : EntryState × Nat) :=
  if B<infCost then decide (x.2+lower rs x.1≤B) else true

def cppPost (x : EntryState × Nat) : EntryState × Nat :=
  (x.1,x.2+(x.1.a+x.1.l)+x.1.b.natAbs)

def cppSaved (B : Nat) (rs : List Layer) (xs : Calls) :=
  (xs.filter (cppGuard B rs)).map cppPost

theorem cpp_guard {B : Nat} (h : B≤infCost) (rs : List Layer) (x : EntryState × Nat) :
    cppGuard B rs x=testLimit B (x.2+lower rs x.1) := by
  unfold cppGuard testLimit
  split
  · rename_i lt
    simp [Nat.ne_of_lt lt]
  · simp [show B=infCost by omega]
#print axioms cpp_guard

theorem cpp_guard_table (n D i B : Nat) (r : Nat → Layer) (idx : ∀ j, j≤D → (r j).idx=j)
    (x : EntryState × Nat) (p : right x.1≤n) (q : left x.1≤n) :
    (if B<infCost then decide (x.2+tableLower n D r i x.1≤B) else true)=
      cppGuard B (tailLayers r D (i+1)) x := by
  rw [table_lower n D r idx i _ p q]; rfl
#print axioms cpp_guard_table

theorem cpp_post (t : EntryState) (v : Nat) :
    cppPost (t,v)=(t,v+cut t) := by
  simp [cppPost,cut,Nat.add_assoc]
#print axioms cpp_post

theorem cpp_saved_flat {α : Type} (B : Nat) (rs : List Layer) (xs : List α) (g : α → Calls) :
    cppSaved B rs (xs.flatMap g)=xs.flatMap (fun x => cppSaved B rs (g x)) := by
  simp only [cppSaved,List.filter_flatMap,List.map_flatMap]
#print axioms cpp_saved_flat

theorem cpp_saved_break (B : Nat) (rs : List Layer) (xs : Calls) :
    cppSaved B rs (xs.takeWhile (cppGuard B rs))=(xs.takeWhile (cppGuard B rs)).map cppPost := by
  suffices (xs.takeWhile (cppGuard B rs)).filter (cppGuard B rs)=xs.takeWhile (cppGuard B rs) by
    rw [cppSaved,this]
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : cppGuard B rs x <;> simp [h,ih]
#print axioms cpp_saved_break

theorem cpp_range_fit {rs : List Layer} {t : EntryState} {n : Nat}
    (h : Fits rs t) (a : (rs.map targets).sum≤n) (b : (rs.map holes).sum≤n) :
    right t≤n ∧ left t≤n := by
  unfold Fits at h
  omega
#print axioms cpp_range_fit
end Scan
end P2775Temporal
