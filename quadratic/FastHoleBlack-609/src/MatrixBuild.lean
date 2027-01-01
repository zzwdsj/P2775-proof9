import MatrixPrice
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {M R D L : PairList Nat} {u k Y X Z : List Nat} {c : Nat}

theorem estimate_perm (T : RootedTree) (s : Nat) {a b : List Nat}
    (pa : X.Perm a) (pb : Y.Perm b) :
    estimate T s X Y=estimate T s a b := by
  have hx : weight (radial T s) X=weight (radial T s) a := weight_perm pa _
  have hy : weight (radial T s) Y=weight (radial T s) b := weight_perm pb _
  rw [estimate,estimate,hx,hy,line_perm pa pb]
#print axioms estimate_perm

theorem Matrix.rematch (g : Matrix T s Q E u k c M R Y)
    (p : (src M).Perm (src L)) (q : (dst M).Perm (dst L)) :
    Matrix T s Q E u k c L R Y :=
  ⟨p.nodup_iff.mp g.initND,fun x m => g.stock x (p.mem_iff.mpr m),q.symm.trans g.targets,
    g.relND,g.release,g.cover,g.waitFor⟩
#print axioms Matrix.rematch

-- This part of the inverse needs source/target lists, not a matching witness.
theorem build_initial (vs : T.valid s) (ns : s≠T.root) (pk : Good T s Q)
    (initND : (src D++X).Nodup) (stock : ∀ x∈src D++X, E x=true ∧ 0<level T s x)
    (targets : (dst D++Z).Perm (List.replicate c (T.par s)++Y))
    (relND : (src R).Nodup)
    (release : ∀ e∈R, Tasks T s Q e.1 ∧ 0<level T s e.1 ∧
      ∃ j∈layers Q, level T s e.1<j ∧ j<level T s e.2)
    (cover : Covers (Tasks T s Q) ((u++k)++(Y++dst R)))
    (waitFor : ∀ x∈k, Delayed T s Q x)
    (len : X.length=Z.length) (agree : ∀ e∈D, level T s e.1=level T s e.2)
    (direct : ∀ e∈D, T.cutTree.distance e.1 e.2+2=radial T s e.1+radial T s e.2) :
    let B := entered (T.par s) u k R
    ∃ F b, FrontPlan T s Q E F u k b ∧ b.length=c ∧
      (∀ x, x∈src D++X ↔ (false,x)∈b++F.map Prod.fst) ∧
      frontPrice T s F u k b+2*D.length ≤
        estimate T s (src D++X) (dst D++Z)+estimate T s (src B) (dst B) := by
  have pos : OnAxis T s Z := by
    intro z m
    rcases List.mem_append.mp (targets.mem_iff.mp (List.mem_append_right _ m)) with h|h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      have l : level T s (T.par s)=1 :=
        (center_level vs (i:=1) (by have := T.depth_step _ vs ns; omega)).1
      omega
    · have t := (cover.2 z).mp (List.mem_append_right _ (List.mem_append_left _ h))
      exact task_vertex_positive (ascent_spine vs) pk t
  obtain ⟨M,sm,dm,_,price⟩ := tree_match vs
    (fun x m => (stock x (List.mem_append_right _ m)).2) pos len agree direct
  have a : (src (D++M)).Perm (src D++X) := by
    rw [src,List.map_append]; exact sm.append_left _
  have b : (dst (D++M)).Perm (dst D++Z) := by
    rw [dst,List.map_append]; exact dm.append_left _
  have g : Matrix T s Q E u k c (D++M) R Y :=
    ⟨a.nodup_iff.mpr initND,fun x m => stock x (a.mem_iff.mp m),b.trans targets,
      relND,release,cover,waitFor⟩
  obtain ⟨F,I,p,l,e,h⟩ := g.plan
  dsimp only
  refine ⟨F,I,p,l,fun x => a.mem_iff.symm.trans (e x),?_⟩
  rw [h,g.forward vs ns pk,cost_append]
  omega
#print axioms build_initial

end Scan
end P2775Temporal
