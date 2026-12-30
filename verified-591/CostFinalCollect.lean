import CostFinalPath
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

-- Parameterized mask covers the two neighbours skipped by run, and the
-- different exclusions at other / inner / peer. Test every raw edge.
def sweep (allow : Nat → Bool) (body : Nat → List Tick) (vs : List Nat) :=
  vs.flatMap fun v => Tick.edge v :: (if allow v then body v else [])

theorem sweep_included (g : Nat → List Nat) (allow : Nat → Bool)
    (body : Nat → List Tick) (F : Nat → List Nat) (vs : List Nat)
    (ih : ∀ v∈vs.filter allow, Included g (body v) (F v)) :
    Included g (sweep allow body vs) ((vs.filter allow).flatMap F) vs.length := by
  induction vs with
  | nil => simp [Included,sweep,walkBill,starts]
  | cons v vs recu =>
    have a := recu fun u m => ih u (List.mem_filter.mpr
      ⟨.tail _ (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩)
    obtain ⟨d,c⟩ := a
    cases e : allow v with
    | false =>
      simpa [Included,sweep,starts,e,Nat.add_assoc] using And.intro d (Nat.succ_le_succ c)
    | true =>
      obtain ⟨h,b⟩ := ih v (List.mem_filter.mpr ⟨.head _,e⟩)
      have q := h.append d
      simp only [Included,starts,sweep,List.flatMap_cons,List.filter_cons,e,if_true,
        List.cons_append,List.filterMap_cons,List.filterMap_append,walkBill,List.map_append,
        sum_append,List.length_cons,List.length_append] at *
      exact ⟨q,by omega⟩
#print axioms sweep_included

def collectTicks (g : Nat → List Nat) : Nat → Nat → Nat → List Tick
  | 0,_,_ => []
  | k+1,u,p => .enter u :: (sweep (· != p) (fun v => collectTicks g k v u) (g u) ++ [.leave])

theorem collect_included (g : Nat → List Nat) (k u p : Nat) :
    Included g (collectTicks g k u p) (tour g k u p) := by
  induction k generalizing u p with
  | zero => simp [Included,collectTicks,tour,starts,walkBill]
  | succ k ih =>
    obtain ⟨a,b⟩ := sweep_included g (· != p) (fun v => collectTicks g k v u)
      (fun v => tour g k v u) (g u) (fun v _ => ih v u)
    have q := a.cons₂ u
    rw [collectTicks,tour]
    simp only [Included,starts,List.filterMap_cons,List.filterMap_append,List.filterMap_nil,
      List.append_nil,List.length_cons,List.length_append,List.length_nil,walkBill,
      List.map_cons,List.sum_cons] at *
    exact ⟨q,by omega⟩
#print axioms collect_included

def groupTicks (G : Adj T) (u : Nat) (allow : Nat → Bool) :=
  Tick.enter u :: (sweep allow (fun v => collectTicks G.g T.vertices.length v u) (G.g u)
    ++ [.leave])

theorem group_included (G : Adj T) (u : Nat) (allow : Nat → Bool) :
    Included G.g (groupTicks G u allow)
      (u :: ((G.g u).filter allow).flatMap (fun v => tour G.g T.vertices.length v u)) := by
  obtain ⟨a,b⟩ := sweep_included G.g allow (fun v => collectTicks G.g T.vertices.length v u)
    (fun v => tour G.g T.vertices.length v u) (G.g u) (fun v _ => collect_included _ _ _ _)
  have q := a.cons₂ u
  simp only [Included,groupTicks,starts,List.filterMap_cons,List.filterMap_append,List.filterMap_nil,
    List.append_nil,List.length_cons,List.length_append,List.length_nil,walkBill,
    List.map_cons,List.sum_cons] at *
  exact ⟨q,by omega⟩
#print axioms group_included

theorem fork_collect (j : Job T W) (u : Nat) (vu : T.valid u) (allow : Nat → Bool)
    (pre rest : List Tick) (eq : groupTicks j.adj u allow=pre++rest) :
    pre.length≤forestWork j ∧ (starts pre).Nodup ∧
    (starts pre).length≤T.vertices.length ∧ active pre≤T.vertices.length ∧
    lineSize pre≤T.vertices.length := by
  let xs := (j.adj.g u).filter allow
  let F := fun v => tour j.adj.g T.vertices.length v u
  have kids : ChildList T u xs :=
    ⟨vu,List.filter_sublist.nodup (j.adj.nd _ vu),fun v m =>
      rooted_edge_to_cut T ((j.adj.edges u vu v).mp (List.mem_filter.mp m).1)⟩
  have down (v) (m : v∈xs) := tour_tree j.adj T.vertices.length v u (kids.edge v m).2.1
  have sub (v) (m : v∈xs) : F v ⊆ branchVertices T u v :=
    (down v m).2.2 (kids.edge v m)
  apply tick_prefix j (group_included j.adj u allow) _ _ pre rest eq
  · refine List.nodup_cons.mpr ⟨?_,kids.separate F (fun v m => (down v m).1) sub⟩
    intro h
    obtain ⟨v,m,a⟩ := List.mem_flatMap.mp h
    exact center_not_branch _ _ _ (limb_true.mp (List.mem_filter.mp (sub v m a)).2)
  intro x m
  rcases List.mem_cons.mp m with rfl|a
  · exact vu
  obtain ⟨v,m,b⟩ := List.mem_flatMap.mp a
  exact (down v m).2.1 b
#print axioms fork_collect

def sideTicks (j : Job T W) (i : Nat) :=
  let path := ascent T W.robot
  groupTicks j.adj (path i) (fun z =>
    decide ((0<i → z≠path (i-1)) ∧ (i<T.dep W.robot → z≠path (i+1))))

theorem side_included (j : Job T W) (i : Nat) (hi : i≤T.dep W.robot) :
    Included j.adj.g (sideTicks j i) (visitRow j i) := by
  let u := ascent T W.robot i
  let roots := sideRoots j.adj.g (ascent T W.robot) (T.dep W.robot) i
  have e : roots.flatMap (j.adj.dfs T.vertices.length) =
      roots.flatMap (fun v => tour j.adj.g T.vertices.length v u) := by
    apply congrArg List.flatten
    apply List.map_congr_left
    intro v m
    obtain ⟨vv,h⟩ := j.adj.side_child j.vs hi m
    have a := tour_dfs j.adj T.vertices.length v vv h.1
    rw [h.2] at a
    exact a.symm
  change Included _ _ (u :: roots.flatMap _)
  rw [e]
  exact group_included _ _ _
#print axioms side_included

def setupTicks (j : Job T W) :=
  (List.range (T.dep W.robot+1)).reverse.flatMap (sideTicks j)

theorem side_prefix (j : Job T W) (pre rest : List Tick) (eq : setupTicks j=pre++rest) :
    pre.length≤forestWork j ∧ (starts pre).Nodup ∧
    (starts pre).length≤T.vertices.length ∧ active pre≤T.vertices.length ∧
    lineSize pre≤T.vertices.length := by
  have aux (l : List Nat) (ok : ∀ i∈l, i≤T.dep W.robot) :
      Included j.adj.g (l.flatMap (sideTicks j)) (l.flatMap (visitRow j)) := by
    induction l with
    | nil => simp [Included,starts,walkBill]
    | cons i l ih =>
      obtain ⟨a,b⟩ := side_included j i (ok i (.head _))
      obtain ⟨d,c⟩ := ih fun x m => ok x (.tail _ m)
      have q := a.append d
      simp only [Included,List.flatMap_cons,starts,List.filterMap_append,List.length_append,
        walkBill,List.map_append,sum_append] at *
      exact ⟨q,by omega⟩
  let l := List.range (T.dep W.robot+1)
  have p : (l.reverse.flatMap (visitRow j)).Perm (visitForest j) :=
    (List.reverse_perm l).flatMap_right _
  have a := forest_ok j
  exact tick_prefix j (aux l.reverse (fun _ m =>
    Nat.le_of_lt_succ (List.mem_range.mp (List.mem_reverse.mp m))))
    (p.symm.nodup a.1) (fun _ m => a.2.1 (p.mem_iff.mp m)) pre rest eq
#print axioms side_prefix
end P2775Temporal.Scan.Phys
