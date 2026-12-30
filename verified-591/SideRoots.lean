import CountedEntry
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u i x y z n : Nat} {A : Holes}

-- Endpoints included. Only indices that exist are compared.
def sideRoots (g : Nat → List Nat) (line : Nat → Nat) (D i : Nat) :=
  (g (line i)).filter fun z =>
    decide ((0<i → z≠line (i-1)) ∧ (i<D → z≠line (i+1)))

theorem valid_direction (vu : T.valid u) (vx : T.valid x) (ne : x≠u) :
    ∃ z, T.cutTree.edge u z ∧ Inside T u z x := by
  obtain ⟨l,w,nd⟩ := actual_connected T vu vx
  cases w with
  | nil => contradiction
  | cons a tail =>
    have e := rooted_edge_to_cut T a
    exact ⟨_,e,walk_stays_branch e (P2775Tree.Walk.map_edges
      (fun _ _ h => rooted_edge_to_cut T h) tail) (branch_self e.2.2) (List.nodup_cons.mp nd).1⟩
#print axioms valid_direction

theorem Adj.side_child (G : Adj T) (vs : T.valid s) (hi : i≤T.dep s)
    (m : z∈sideRoots G.g (ascent T s) (T.dep s) i) :
    T.valid z ∧ Child T.par T.root (ascent T s i) z := by
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  have e := (G.edges _ (ascent_level vs hi).1 z).mp a
  refine ⟨e.2.1,e.2.2.resolve_left ?_⟩
  rintro ⟨ne,eq⟩
  have lt : i<T.dep s := Nat.lt_of_le_of_ne hi (fun h => ne (h.symm ▸ ascent_root vs))
  exact (of_decide_eq_true b).2 lt eq.symm
#print axioms Adj.side_child

theorem Adj.side_iff (G : Adj T) (vs : T.valid s) (hi : i≤T.dep s) (vx : T.valid x) :
    (∃ z∈sideRoots G.g (ascent T s) (T.dep s) i, Inside T (ascent T s i) z x) ↔
      level T s x=i ∧ x≠ascent T s i := by
  have sp := ascent_spine vs
  have vu := (ascent_level vs hi).1
  have prev (p : 0<i) : T.cutTree.edge (ascent T s (i-1)) (ascent T s i) := by
    simpa only [Nat.sub_add_cancel p] using spine_edge sp (i:=i-1) (by omega)
  constructor
  · rintro ⟨z,m,b⟩
    obtain ⟨a,h⟩ := List.mem_filter.mp m
    have ez := rooted_edge_to_cut T ((G.edges _ vu z).mp a)
    have out (y) (ey : T.cutTree.edge (ascent T s i) y) (ne : z≠y) :
        ¬Inside T (ascent T s i) y x :=
      branch_disjoint T.cutTree.compatible ez.2.2 ey.2.2
        (sep_valid (T:=T.cutTree) ez.2.1 ey.2.1 ne) x b
    have lo : i≤level T s x := by
      by_cases p : 0<i
      · exact (projection_branch sp p hi x).mpr ((opposite_branch (prev p).2.2 x).mp
          (out _ (CutTree.edge_symm (prev p)) ((of_decide_eq_true h).1 p)))
      omega
    have top := level_cap vs x
    have up : level T s x≤i := by
      by_cases p : i<T.dep s
      · exact Nat.le_of_not_lt fun g => out _ (spine_edge sp p)
          ((of_decide_eq_true h).2 p) ((projection_branch sp (j:=i+1) (by omega) p x).mp g)
      omega
    exact ⟨by omega,by rintro rfl; exact center_not_branch _ _ _ b⟩
  rintro ⟨eq,off⟩
  obtain ⟨z,e,b⟩ := valid_direction vu vx off
  refine ⟨z,List.mem_filter.mpr ⟨(G.edges _ vu z).mpr (cut_edge_to_rooted T e),
    decide_eq_true ⟨?_,?_⟩⟩,b⟩
  · intro p h
    subst z
    exact (opposite_branch (prev p).2.2 x).mpr
      ((projection_branch sp p hi x).mp (Nat.le_of_eq eq.symm)) b
  intro p h
  subst z
  have : i+1≤level T s x := (projection_branch sp (j:=i+1) (by omega) p x).mpr b
  omega
#print axioms Adj.side_iff
end Scan
end P2775Temporal
