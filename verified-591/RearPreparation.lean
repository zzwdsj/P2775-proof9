import EntryGeometry
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}

structure RearPrep (T : RootedTree) (s : Nat) (A : Holes) (d : List Nat)
    (y : Nat) (H : Holes) (p : PairList Nat) : Prop where
  walk : Walk T.cutTree.edge s d y
  clear : ∀ x∈s::d, H x=true
  valid : ValidHoles T.cutTree H
  delta : Delta A H p
  localPairs : ∀ e∈p, T.cutTree.avoid s e.1 e.2
  chosen : ∃ a l, d=a::l ∧ T.cutTree.edge s a ∧
    ∀ e∈p, Inside T s a e.1 ∧ Inside T s a e.2

theorem RearPrep.run {d H} (h : RearPrep T s A d y H p)
    (va : ValidHoles T.cutTree A) :
    Primitive T.cutTree (cost T.cutTree.distance p) d ⟨s,A⟩ ⟨y,H⟩ := by
  have r := h.delta.run va h.valid h.localPairs
  simpa using r.append (h.walk.run H h.clear)

theorem rear_normalize {d} (down : Descent T s d y) (ne : s≠T.root)
    (vs : T.valid s) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (run : Primitive T.cutTree n d ⟨s,A⟩ ⟨y,B⟩) :
    ∃ H p k, RearPrep T s A d y H p ∧
      Primitive T.cutTree k [] ⟨y,H⟩ ⟨y,B⟩ ∧ cost T.cutTree.distance p + k ≤ n := by
  have nd := (descent_simple down (trace_valid_mem run vs)).1
  obtain ⟨i,j,E,sum,pre,_,post,clear⟩ := straight_primitive run vs ha nd
  have ve := (primitive_valid_final pre vs va).2
  obtain ⟨q,hq,b,safe⟩ := stationary_components vs ne va ha (clear s (.head _)) pre
  have walk : Walk T.cutTree.edge s d y := trace_walk run
  cases d with
  | nil => cases down
  | cons a l =>
    have edge : T.cutTree.edge s a := (trace_first run).1
    have tail : Walk T.cutTree.edge a l y := by cases walk; assumption
    have ns := (List.nodup_cons.mp nd).1
    have inside := all_in_branch edge tail (branch_self edge.2.2) ns
    have iy := walk_stays_branch edge tail (branch_self edge.2.2) ns
    obtain ⟨p,r,perm,early,late⟩ := split_pairs q (fun e => Inside T s a e.2)
    have h := hq.permute perm
    have same : ∀ e∈p++r, T.cutTree.avoid s e.1 e.2 :=
      fun e he => safe e (perm.mem_iff.mpr he)
    have av : ∀ e∈r, T.cutTree.avoid y e.1 e.2 := by
      intro e he
      have iff := branch_iff_of_avoid edge (same e (List.mem_append.mpr (.inr he)))
      exact avoid_outside_branch T.cutTree.compatible edge.2.2 iy
        (fun g => late e he (iff.mp g)) (late e he)
    obtain ⟨rest,saved⟩ := h.delay va ve av
    rw [cost_perm _ perm,cost_append] at b
    refine ⟨execute A p,p,_,⟨walk,?_,h.mid_valid va ve,h.factor.1,?_,a,l,rfl,edge,?_⟩,
      rest.append post,by omega⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h.keep ha (clear _ (.head _)) (List.sublist_append_left _ _)
      · exact saved x (clear x (.tail _ hx)) fun e he eq => late e he (eq.symm ▸ inside x hx)
    · exact fun e he => same e (List.mem_append.mpr (.inl he))
    · intro e he
      have iff := branch_iff_of_avoid edge (same e (List.mem_append.mpr (.inl he)))
      exact ⟨iff.mpr (early e he),early e he⟩

#print axioms rear_normalize
end P2775Temporal
