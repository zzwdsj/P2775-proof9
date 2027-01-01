import ProgramSpec
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

theorem other_axis {d : Nat} (ax : Axis T y s (d+1)) :
    let a := ascent T y d
    Axis T y a d ∧ Axis T a s 1 := by
  have dep := ax.strict
  obtain ⟨valid,e⟩ := ascent_level ax.vy (i:=d) (by omega)
  exact ⟨⟨ax.vy,by omega,rfl,by intro h; rw [h,T.root_depth] at e; omega⟩,
    ⟨valid,by omega,ax.top,ax.ne⟩⟩
#print axioms other_axis

theorem other_group {d : Nat} (ax : Axis T y s (d+1)) (pos : 0<d) (A : Holes) :
    otherPoints T A y s (d+1)=nearest (T.cutTree.distance s)
      (points T A (siblings T s (ascent T y d))) := by
  obtain ⟨pre,last⟩ := other_axis ax
  unfold otherPoints points
  congr 1
  apply List.filter_congr
  intro x _
  apply congrArg (fun b => A x && b)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,last.sibling,pre.proj]
  omega
#print axioms other_group

def Adj.otherDepths (G : Adj T) (A : Holes) (s y d : Nat) :=
  if d=0 then [] else ordered (G.peerDepths A s (ascent T y d))

theorem Adj.other_perm (G : Adj T) {d : Nat} (ax : Axis T y s (d+1)) (A : Holes) :
    G.otherDepths A s y d=(otherPoints T A y s (d+1)).map (T.cutTree.distance s) := by
  unfold Adj.otherDepths
  split
  · rename_i e
    subst d
    simp [otherPoints,nearest,show T.vertices.filter (fun _ => false)=[] from List.filter_eq_nil_iff.mpr (by simp)]
  · rename_i ne
    obtain ⟨pre,last⟩ := other_axis ax
    rw [other_group ax (by omega)]
    exact ordered_map (G.peer_perm A ax.vs ax.ne ((G.kid ax.vs ax.ne).mpr
      ⟨last.vy,pre.ne,last.top⟩))
#print axioms Adj.other_perm

theorem Adj.actual_bins (G : Adj T) {d m g : Nat} {H : Holes}
    (ax : Axis T y s (d+1)) (ch : ChosenGroups T A H (ascent T y 1) y m g) :
    let b := G.vectors A (ascent T y 1) y
    let adj := b.adjust m g
    adj.1=adjustPrice T A (ascent T y 1) y m g ∧
    Bins.mk adj.2.1 (G.otherDepths A s y d) adj.2.2=forkDepths T A y s (d+1) m g := by
  have one := ax.first_axis (by omega)
  have my := (G.kid (y:=y) one.vs one.ne).mpr ⟨ax.vy,by
    intro e; have h := ax.strict; rw [e,T.root_depth] at h; omega,rfl⟩
  obtain ⟨a,b,c⟩ := fork_depths ch one s (d+1)
  dsimp only
  rw [G.vector_adjust A one.vs one.ne my,G.other_perm ax]
  simp only [← a,← b,← c,and_self]
#print axioms Adj.actual_bins
end Scan
end P2775Temporal
