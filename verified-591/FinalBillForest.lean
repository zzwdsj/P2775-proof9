import FinalIntOffer
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

def visitRow (j : Job T W) (i : Nat) :=
  let s := W.robot
  let roots := sideRoots j.adj.g (ascent T s) (T.dep s) i
  ascent T s i :: roots.flatMap (j.adj.dfs T.vertices.length)

theorem visit_row_ok (j : Job T W) (i : Nat) (h : i≤T.dep W.robot) :
    (visitRow j i).Nodup ∧ ∀ u∈visitRow j i, T.valid u ∧ level T W.robot u=i := by
  have e := j.adj.side_vertices j.vs h
  have nd := e.symm.nodup (List.filter_sublist.nodup T.nd)
  refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
  · intro m
    have a := (List.mem_filter.mp (e.mem_iff.mp m)).2
    exact (of_decide_eq_true a).2 rfl
  intro u m
  rcases List.mem_cons.mp m with rfl|b
  · exact ⟨(ascent_level j.vs h).1,(center_level j.vs h).1⟩
  obtain ⟨v,q⟩ := List.mem_filter.mp (e.mem_iff.mp b)
  exact ⟨v,(of_decide_eq_true q).1⟩
#print axioms visit_row_ok

def visitForest (j : Job T W) :=
  (List.range (T.dep W.robot+1)).flatMap (visitRow j)

theorem forest_ok (j : Job T W) :
    (visitForest j).Nodup ∧ visitForest j ⊆ T.vertices ∧
    (visitForest j).length≤T.vertices.length := by
  have nd : (visitForest j).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i m => (visit_row_ok j i (Nat.le_of_lt_succ (List.mem_range.mp m))).1,?_⟩
    have aux (l : List Nat) (sub : ∀ i∈l, i≤T.dep W.robot) (d : l.Nodup) :
        l.Pairwise (fun i k => ∀ x∈visitRow j i, ∀ y∈visitRow j k, x≠y) := by
      induction l with
      | nil => simp
      | cons i l ih =>
        obtain ⟨no,tail⟩ := List.nodup_cons.mp d
        refine List.pairwise_cons.mpr ⟨?_,ih (fun y m => sub y (.tail _ m)) tail⟩
        intro k mk x mx y my eq
        subst y
        have a := ((visit_row_ok j i (sub i (.head _))).2 x mx).2
        have b := ((visit_row_ok j k (sub k (.tail _ mk))).2 x my).2
        exact no ((a.symm.trans b).symm ▸ mk)
    exact aux _ (fun _ m => Nat.le_of_lt_succ (List.mem_range.mp m)) List.nodup_range
  have sub : visitForest j ⊆ T.vertices := by
    intro u m
    obtain ⟨i,a,b⟩ := List.mem_flatMap.mp m
    exact ((visit_row_ok j i (Nat.le_of_lt_succ (List.mem_range.mp a))).2 u b).1
  exact ⟨nd,sub,distinct_length nd sub⟩
#print axioms forest_ok

-- A complete pass includes the line itself. Each call pays for entry,
-- return, and adjacency-loop exit in addition to individual edge tests.
def forestWork (j : Job T W) :=
  ((visitForest j).map fun u => (j.adj.g u).length+3).sum

theorem forest_bound (j : Job T W) :
    let n := T.vertices.length
    forestWork j≤n*(n+3) ∧ 2*forestWork j≤setupEvents n := by
  intro n
  obtain ⟨_,sub,cap⟩ := forest_ok j
  have h : forestWork j≤n*(n+3) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ cap)
    apply map_cap
    intro u m
    have v : T.valid u := sub m
    exact Nat.add_le_add_right (distinct_length (j.adj.nd _ v)
      (fun x a => ((j.adj.edges _ v x).mp a).2.1)) _
  refine ⟨h,?_⟩
  rw [Nat.mul_add] at h
  unfold setupEvents
  omega
#print axioms forest_bound
end P2775Temporal.Scan.Phys
