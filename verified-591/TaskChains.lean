import ServiceTracks
namespace P2775Temporal
open P2775Tree P2775Staged

def labelTasks (tasks : List TaskWindow) (tag : TaskWindow→Nat) (i : Nat) :=
  tasks.filter (fun t=>tag t==i)

theorem labelTask_mem {tasks : List TaskWindow} {tag : TaskWindow→Nat} {i : Nat} {t : TaskWindow} :
    t∈labelTasks tasks tag i ↔ t∈tasks ∧ tag t=i := by
  simp [labelTasks]

def chainCost (d : Nat→Nat→Nat) (start : Nat) : List TaskWindow→Nat
  | [] => 0
  | t::ts => d start t.vertex+chainCost d t.vertex ts

theorem chainCost_eq_times (d : Nat→Nat→Nat) (pos : Nat→Nat) (a : Nat) (L : List TaskWindow)
    (h : ∀ t∈L, pos t.first=t.vertex) :
    chainCost d (pos a) L=serviceCost d pos a (L.map TaskWindow.first) := by
  induction L generalizing a with
  | nil => rfl
  | cons t L ih =>
    have ht := h t (by simp)
    have htail := ih t.first (fun s hs=>h s (by simp [hs]))
    simp only [chainCost,List.map_cons,serviceCost]
    rw [ht] at htail ⊢
    rw [htail]

-- One list per original label; consecutive tasks of that label are
-- separated by a completed lifetime. Each original label can be an
-- initial supply once; each task can be the source of a subsequent
-- release once. Distinct labels start at distinct original holes.
-- This represents the complete matching as disjoint labelled chains
-- rather than flattening them into a table of pairs.
structure LabelTaskChains {d : Nat→Nat→Nat} {n N} (H : History d n N)
    (tasks : List TaskWindow) (obstacle : Nat→Nat) where
  tag : TaskWindow→Nat
  taskDistinct : (tasks.map TaskWindow.vertex).Nodup
  located : ∀ t∈tasks, tag t<N ∧ H.at t.first (tag t)=t.vertex
  separated : ∀ i, (labelTasks tasks tag i).Pairwise (fun p q=>p.last<q.first)
  startDistinct : ∀ i j, i<N → j<N → H.at 0 i=H.at 0 j → i=j
  budget : sumN N (fun i=>chainCost d (H.at 0 i) (labelTasks tasks tag i))≤sumN n obstacle

theorem build_task_chains {d : Nat→Nat→Nat} {n N} (H : History d n N)
    (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z≤d x y+d y z)
    (obstacle : Nat→Nat) (transport : ∀ k, k<n → LabelCost d (H.pos k) (H.pos (k+1))≤obstacle k)
    (tasks : List TaskWindow) (nd : (tasks.map TaskWindow.vertex).Nodup)
    (active : ∀ t∈tasks, Active H t)
    (chronological : tasks.Pairwise (fun p q=>p.first≤q.first)) :
    Nonempty (LabelTaskChains H tasks obstacle) := by
  classical
  let tag := fun t : TaskWindow => if h : t∈tasks then
    Classical.choose (assigned_label_exists H t (active t h)) else 0
  have located : ∀ t∈tasks, tag t<N ∧ H.at t.first (tag t)=t.vertex := by
    intro t ht
    simp only [tag,dif_pos ht]
    exact Classical.choose_spec (assigned_label_exists H t (active t ht))
  have distinct : tasks.Pairwise (fun p q=>p.vertex≠q.vertex) := List.pairwise_map.mp nd
  have separated : ∀ i, (labelTasks tasks tag i).Pairwise (fun p q=>p.last<q.first) := by
    intro i
    have h := (chronological.and distinct).filter (fun t=>tag t==i)
    apply List.Pairwise.imp_of_mem _ h
    intro p q hp hq hrel
    have hp' := labelTask_mem.mp hp
    have hq' := labelTask_mem.mp hq
    have hl := located p hp'.1
    have hr := located q hq'.1
    rw [hp'.2] at hl
    rw [hq'.2] at hr
    exact same_label_separated H p q (active p hp'.1) (active q hq'.1) hrel.2 hl.1 hl.2 hr.2 hrel.1
  have startDistinct : ∀ i j, i<N → j<N → H.at 0 i=H.at 0 j → i=j := by
    intro i j hi hj he
    apply nodup_index_unique (H.pos 0) (H.nodup 0 (by omega)) i j
    · rw [H.size 0 (by omega)]; exact hi
    · rw [H.size 0 (by omega)]; exact hj
    · exact he
  let times := fun i=> (labelTasks tasks tag i).map TaskWindow.first
  have order : ∀ i, i<N → (times i).Pairwise (·≤·) := by
    intro i hi
    exact (chronological.filter (fun t=>tag t==i)).map _ (fun _ _ h=>h)
  have bounds : ∀ i, i<N → ∀ t∈times i, t≤n := by
    intro i hi k hk
    rcases List.mem_map.mp hk with ⟨t,ht,he⟩
    have h1 := (active t (labelTask_mem.mp ht).1).1
    have h2 := t.duration
    omega
  have hcost := total_service_bound H diag tri obstacle transport times order bounds
  have eq : sumN N (fun i=>chainCost d (H.at 0 i) (labelTasks tasks tag i)) =
      sumN N (fun i=>serviceCost d (fun k=>H.at k i) 0 (times i)) := by
    apply sumN_congr
    intro i hi
    apply chainCost_eq_times d (fun k=>H.at k i) 0 (labelTasks tasks tag i)
    intro t ht
    have hh := located t (labelTask_mem.mp ht).1
    rw [(labelTask_mem.mp ht).2] at hh
    exact hh.2
  exact ⟨⟨tag,nd,located,separated,startDistinct,eq.symm ▸ hcost⟩⟩

-- For the actual park-layer windows, strict chronological separation
-- is precisely the existence of an intervening parking layer.
theorem reuse_implies_strict_park (parks : List Nat) {i j : Nat}
    (hij : i<j) (h : lastEpoch parks i<firstEpoch parks j) :
    ∃ r∈parks, i<r ∧ r<j :=
  (strict_park_iff parks hij).mp h

#print axioms build_task_chains
end P2775Temporal
