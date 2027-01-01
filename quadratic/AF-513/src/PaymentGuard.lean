import GridSpec
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {y s d : Nat} {A : Holes}
open Pay

def Adj.otherSize (G : Adj T) (A : Holes) (s y d : Nat) :=
  if d=0 then 0 else (G.vectors A s (ascent T y d)).sizeG

theorem Adj.peer_size (G : Adj T) (A : Holes) (ax : Axis T y s (d+1)) :
    (G.vectors A (ascent T y 1) y).sizeG=branchCount T y 1 := by
  have a := ax.first_axis (by omega)
  have m := (G.kid (y:=y) a.vs a.ne).mpr ⟨ax.vy,by
    intro e; have h := ax.strict; rw [e,T.root_depth] at h; omega,rfl⟩
  rw [axis_peer a]
  exact (G.vector_counts A a.vs a.ne m).2.2.2
#print axioms Adj.peer_size

theorem Adj.other_size (G : Adj T) (A : Holes) (ax : Axis T y s (d+1)) (h : 0<d) :
    G.otherSize A s y d=branchCount T y (d+1) := by
  obtain ⟨pre,last⟩ := other_axis ax
  have m := (G.kid ax.vs ax.ne).mpr ⟨last.vy,pre.ne,last.top⟩
  rw [Adj.otherSize,if_neg (Nat.ne_of_gt h),(G.vector_counts A ax.vs ax.ne m).2.2.2]
  unfold branchCount
  rw [ax.top]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,last.sibling,pre.proj]
  omega
#print axioms Adj.other_size

def cppAllowed (peer other d : Nat) (r z : Pay) :=
  (r≠NONE → 0<peer) ∧ (z≠NONE → 0<d ∧ 0<other) ∧
  (r=Y → 0<d) ∧ (z=Y → r≠NONE)

theorem Adj.allowed_spec (G : Adj T) (A : Holes) (ax : Axis T y s (d+1)) (r z : Pay) :
    cppAllowed (G.vectors A (ascent T y 1) y).sizeG (G.otherSize A s y d) d r z ↔
      allowed T y (d+1) r z := by
  rw [cppAllowed,G.peer_size A ax,allowed]
  by_cases h : 0<d
  · rw [G.other_size A ax h]
    simp [h]
  simp [show d=0 by omega]
#print axioms Adj.allowed_spec
end Scan
end P2775Temporal
