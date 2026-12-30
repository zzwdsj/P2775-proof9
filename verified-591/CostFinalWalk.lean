import FinalBillCombined
import MainLine
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

def tour (g : Nat → List Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, u, p => u :: ((g u).filter (· != p)).flatMap fun v => tour g k v u

-- The incoming edge can point in either direction relative to the target.
theorem tour_tree (G : Adj T) (k u p : Nat) (vu : T.valid u) :
    (tour G.g k u p).Nodup ∧ tour G.g k u p ⊆ T.vertices ∧
      (T.cutTree.edge p u → tour G.g k u p ⊆ branchVertices T p u) := by
  induction k generalizing u p with
  | zero => simp [tour]
  | succ k ih =>
    let l := (G.g u).filter (· != p)
    let F := fun v => tour G.g k v u
    have kids : ChildList T u l :=
      ⟨vu,List.filter_sublist.nodup (G.nd _ vu),fun v m =>
        rooted_edge_to_cut T ((G.edges u vu v).mp (List.mem_filter.mp m).1)⟩
    have step (v) (m : v∈l) : (F v).Nodup ∧ F v ⊆ branchVertices T u v :=
      let a := ih v u (kids.edge v m).2.1
      ⟨a.1,a.2.2 (kids.edge v m)⟩
    have desc (x) (h : x∈l.flatMap F) : T.valid x ∧ ∃ v∈l, Inside T u v x := by
      obtain ⟨v,m,e⟩ := List.mem_flatMap.mp h
      obtain ⟨a,b⟩ := List.mem_filter.mp ((step v m).2 e)
      exact ⟨a,v,m,limb_true.mp b⟩
    rw [tour]
    refine ⟨List.nodup_cons.mpr ⟨?_,kids.separate F (fun v m => (step v m).1)
      (fun v m => (step v m).2)⟩,?_,?_⟩
    · intro m
      obtain ⟨v,_,b⟩ := (desc u m).2
      exact center_not_branch _ _ _ b
    · intro x m
      rcases List.mem_cons.mp m with rfl|a
      · exact vu
      exact (desc x a).1
    intro e x m
    rcases List.mem_cons.mp m with rfl|a
    · exact List.mem_filter.mpr ⟨vu,limb_true.mpr (branch_self e.2.2)⟩
    obtain ⟨vx,v,mv,h⟩ := desc x a
    have ne := bne_iff_ne.mp (List.mem_filter.mp mv).2
    exact List.mem_filter.mpr ⟨vx,limb_true.mpr ((opposite_branch e.2.2 x).mp
      (branch_disjoint T.cutTree.compatible (kids.edge v mv).2.2
        (CutTree.edge_symm e).2.2 (sep_valid (T:=T.cutTree) (kids.edge v mv).2.1 e.1 ne) x h))⟩
#print axioms tour_tree

theorem forest_covers (j : Job T W) : T.vertices ⊆ visitForest j := by
  intro x hx
  let i := level T W.robot x
  have hi : i≤T.dep W.robot := level_cap j.vs x
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),?_⟩
  rw [visitRow,List.mem_cons]
  by_cases e : x=ascent T W.robot i
  · exact .inl e
  exact .inr ((j.adj.side_vertices j.vs hi).mem_iff.mpr
    (List.mem_filter.mpr ⟨hx,decide_eq_true ⟨rfl,e⟩⟩))
#print axioms forest_covers

def walkBill (g : Nat → List Nat) (l : List Nat) :=
  (l.map fun u => (g u).length+3).sum

theorem perm_bill {a b : List Nat} (p : a.Perm b) : a.sum=b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ik => exact ih.trans ik
#print axioms perm_bill

theorem walk_subset (j : Job T W) {l : List Nat} (nd : l.Nodup) (sub : l ⊆ T.vertices) :
    l.length≤T.vertices.length ∧ walkBill j.adj.g l≤forestWork j := by
  have p := split_subset nd (forest_ok j).1 (fun _ m => forest_covers j (sub m))
  have e := perm_bill (p.map (fun u => (j.adj.g u).length+3))
  rw [List.map_append,sum_append] at e
  exact ⟨distinct_length nd sub,by unfold walkBill forestWork; omega⟩
#print axioms walk_subset

theorem tour_dfs (G : Adj T) (k u : Nat) (vu : T.valid u) (ne : u≠T.root) :
    tour G.g k u (T.par u)=G.dfs k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [tour,Adj.dfs]
    apply congrArg (List.cons _)
    apply congrArg List.flatten
    apply List.map_congr_left
    intro v m
    obtain ⟨vv,h⟩ := (G.kid vu ne).mp m
    have := ih v vv h.1
    rwa [h.2] at this
#print axioms tour_dfs
end P2775Temporal.Scan.Phys
