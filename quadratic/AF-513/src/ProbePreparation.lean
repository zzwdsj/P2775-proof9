import ProbeDonation
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}

theorem probe_stage (edge : T.cutTree.edge s w) (rear : T.cutTree.edge s y)
    (diff : w≠y) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (run : Primitive T.cutTree n [w] ⟨s,A⟩ ⟨w,B⟩)
    (fw : B w=true) (fs : B s=true) (fy : B y=true) :
    ∃ H k p j, ProbePrep T s w y A H k p ∧
      Primitive T.cutTree j [] ⟨y,H⟩ ⟨y,B⟩ ∧ k + cost T.cutTree.distance p + j ≤ n := by
  have vb := (primitive_valid_final run edge.1 va).2
  have out : ¬Inside T s w y := fun h =>
    branch_disjoint T.cutTree.compatible edge.2.2 rear.2.2
      (sep_valid (T:=T.cutTree) edge.2.1 rear.2.1 diff) y h (branch_self rear.2.2)
  obtain ⟨q,hq,fee,col⟩ := probe_components edge va run
  obtain ⟨a,b,perm,early,late⟩ := split_pairs q
    (fun e => Inside T s w e.2 → e.2=w)
  have h := hq.permute perm
  have front : ∀ e∈b, Inside T s w e.1 ∧ Inside T s w e.2 ∧ e.2≠w := by
    intro e he
    have i : Inside T s w e.2 :=
      Classical.byContradiction fun f => late e he (fun g => False.elim (f g))
    exact ⟨(col e (perm.mem_iff.mpr (List.mem_append.mpr (.inr he)))).mpr i,i,
      fun eq => late e he fun _ => eq⟩
  have safe : ∀ e∈b, T.cutTree.avoid y e.1 e.2 := by
    intro e he
    have f := front e he
    exact avoid_outside_branch T.cutTree.compatible (CutTree.edge_symm edge).2.2
      ((opposite_branch (CutTree.edge_symm edge).2.2 y).mp out)
      ((opposite_branch edge.2.2 e.1).mpr f.1)
      ((opposite_branch edge.2.2 e.2).mpr f.2.1)
  obtain ⟨rest,saved⟩ := h.delay va vb safe
  have hw := saved w fw (fun e he => (front e he).2.2)
  have hy := saved y fy (fun e he eq => out (eq ▸ (front e he).2.1))
  have hs := h.keep ha fs (List.sublist_append_left a b)
  obtain ⟨k,p,eq,prep⟩ := separate_donation edge h.factor.1 hw
    (fun e he => col e (perm.mem_iff.mpr (List.mem_append.mpr (.inl he)))) early
  rw [cost_perm _ perm,cost_append] at fee
  exact ⟨_,k,p,_,⟨edge,rear,out,⟨hw,hs,hy⟩,h.mid_valid va vb,prep⟩,rest,by omega⟩


theorem probe_normalize (va : ValidHoles T.cutTree A)
    (ha : A s=true) (diff : w≠y)
    (run : Primitive T.cutTree n [w,s,y] ⟨s,A⟩ ⟨y,B⟩) :
    ∃ H k p j, ProbePrep T s w y A H k p ∧
      Primitive T.cutTree j [] ⟨y,H⟩ ⟨y,B⟩ ∧ k + cost T.cutTree.distance p + j ≤ n := by
  obtain ⟨edge,⟨z,D⟩,i,j,sum,eq,left,right⟩ := trace_first run
  change z=w at eq
  subst z
  have rear : T.cutTree.edge s y := by
    have walk : Walk T.cutTree.edge w [s,y] y := trace_walk right
    cases walk with
    | cons _ tail => cases tail with | cons h _ => exact h
  obtain ⟨a,b,E,ab,_,pre,_,post,fw,fs,fy⟩ :=
    two_step_normalized right edge.2.1 diff (end_free left ha)
  obtain ⟨H,k,p,r,prep,rest,fee⟩ :=
    probe_stage edge rear diff va ha (left.append pre) fw fs fy
  exact ⟨H,k,p,_,prep,rest.append post,by omega⟩

#print axioms probe_stage
#print axioms probe_normalize
end P2775Temporal

