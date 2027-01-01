import TwinCounts
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

variable {G : Adj T} {h : Nat}

theorem axis_peer (d : Axis T y u 1) :
    branchCount T y 1=T.vertices.countP (siblings T u y) := by
  have e : (fun x => decide (level T y x=1 ∧ x≠ascent T y 1))=siblings T u y := by
    funext x
    rw [d.top]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,d.sibling]
  rw [branchCount,e]
#print axioms axis_peer

theorem outer_eq (dy : Axis T y u 1) (dv : Axis T v u 1) (lt : 1<h) (x : Nat) :
    level T y x=h ↔ level T v x=h := by
  have a := dy.proj x
  have b := dv.proj x
  omega
#print axioms outer_eq

theorem outer_points (dy : Axis T y u 1) (dv : Axis T v u 1)
    (s h : Nat) (A : Holes) : otherPoints T A y s h=otherPoints T A v s h := by
  unfold otherPoints
  congr 1
  apply List.filter_congr
  intro x _
  by_cases lt : 1<h
  · simp [outer_eq dy dv lt x]
  simp [lt]
#print axioms outer_points

theorem Twins.allowed_eq (w : Twins G A u y v) (dy : Axis T y u 1) (dv : Axis T v u 1)
    (ay : Axis T y s h) (av : Axis T v s h) (r z : Pay) :
    allowed T y h r z ↔ allowed T v h r z := by
  have p : branchCount T y 1=branchCount T v 1 := by
    rw [axis_peer dy,axis_peer dv,w.sizes.2.2.2]
  by_cases lt : 1<h
  · have e : branchCount T y h=branchCount T v h := by
      unfold branchCount
      rw [ay.top,av.top]
      congr 1
      funext x
      simp [outer_eq dy dv lt x]
    simp only [allowed,p,e]
  simp [allowed,p,lt]
#print axioms Twins.allowed_eq
end Scan
end P2775Temporal
