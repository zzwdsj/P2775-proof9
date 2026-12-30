import ParkingChoice
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x : Nat} {A B : Holes} {p : PairList Nat}

variable {P : List ParkEntry} {G E : List Event} {v : List Nat}

def rearPoints (T : RootedTree) (s : Nat) (A : Holes) :=
  points T A (back T s (T.par s))

theorem front_level (vs : T.valid s) (ne : s≠T.root) :
    0<level T s x ↔ Inside T s (T.par s) x := by
  have := T.depth_step s vs ne
  exact projection_branch (ascent_spine vs) (j:=1) (by omega) (by omega) x

theorem rear_points (vs : T.valid s) (ne : s≠T.root) (va : ValidHoles T.cutTree A) :
    x∈rearPoints T s A ↔ A x=true ∧ level T s x=0 := by
  simp only [rearPoints,points,List.mem_filter,Bool.and_eq_true,back,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,limb_true,← front_level vs ne]
  constructor
  · exact fun h => ⟨h.2.1,Nat.eq_zero_of_not_pos h.2.2⟩
  · exact fun h => ⟨va x h.1,h.1,by have := h.2; omega⟩

theorem crossing_distance (vs : T.valid s) (ne : s≠T.root)
    (rear : level T s x=0) (front : 0<level T s y) :
    T.cutTree.distance x y =
      T.cutTree.distance s x + 1 + T.cutTree.distance (T.par s) y := by
  have i := (front_level vs ne).mp front
  have o : ¬Inside T s (T.par s) x := fun h => Nat.ne_of_gt ((front_level vs ne).mpr h) rear
  have edge : T.cutTree.edge s (T.par s) :=
    rooted_edge_to_cut T ⟨vs,T.parent_mem s vs ne,.inl ⟨ne,rfl⟩⟩
  have eq := branch_distance T.cutTree.compatible edge.2.2 i o
  change dist T.cutTree.cuts s y = dist T.cutTree.cuts (T.par s) y + 1 at i
  unfold CutTree.distance
  rw [dist_symm _ x y,eq,i]
  omega

theorem locked_cost (vs : T.valid s) (ne : s≠T.root)
    (rule : ∀ e∈E, level T s e.source=0 ∧ 0<level T s e.target) :
    cost T.cutTree.distance (E.map Event.pair) =
      weight (T.cutTree.distance s) (E.map Event.source) + E.length +
      weight (T.cutTree.distance (T.par s)) (E.map Event.target) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have g := rule e (.head _)
    have eq := crossing_distance vs ne g.1 g.2
    have tail := ih (fun z hz => rule z (.tail _ hz))
    simp only [List.map_cons,List.length_cons,weight,List.sum_cons,Event.pair,cost] at tail ⊢
    omega

theorem pair_events {l : List Nat} (eq : l.length=v.length) (k : Nat) :
    ∃ E : List Event, E.map Event.source=l ∧ E.map Event.target=v ∧ ∀ e∈E, e.epoch=k := by
  induction l generalizing v with
  | nil =>
    have := List.length_eq_zero_iff.mp eq.symm
    subst v
    exact ⟨[],rfl,rfl,by simp⟩
  | cons a l ih =>
    cases v with
    | nil => simp at eq
    | cons b v =>
      obtain ⟨E,hs,ht,hk⟩ := ih (by simpa using eq)
      refine ⟨⟨a,b,k⟩::E,by simp [hs],by simp [ht],?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|h
      · rfl
      · exact hk e h

#print axioms crossing_distance
#print axioms locked_cost

-- The front sees only the number of locked supplies. v lists their target tasks.
structure DirectFront (T : RootedTree) (s : Nat) (P : List ParkEntry) (A : Holes)
    (p : PairList Nat) (G : List Event) (v : List Nat) : Prop where
  srcDistinct : (src p).Nodup
  ready : ∀ x∈src p, A x=true
  front : ∀ x∈src p, 0<level T s x
  initialTasks : ∀ x∈dst p, Tasks T s P x
  releases : DistinctSources G
  fromTask : ∀ e∈G, Tasks T s P e.source
  toTask : ∀ e∈G, Tasks T s P e.target
  epoch : ∀ e∈G, e.epoch=lastEpoch (layers P) (level T s e.source)+1
  between : ∀ e∈G, ∃ r∈layers P, level T s e.source<r ∧ r<level T s e.target
  locked : ∀ x∈v, Tasks T s P x ∧ Delayed T s P x
  cover : ∀ x, Tasks T s P x → x∈dst p ++ (v ++ G.map Event.target)
  unique : (dst p ++ (v ++ G.map Event.target)).Nodup

def lockedPrice (T : RootedTree) (s : Nat) (A : Holes) (l : Nat) :=
  weight (T.cutTree.distance s) ((nearest (T.cutTree.distance s) (rearPoints T s A)).take l) + l

def DirectBudget (T : RootedTree) (s : Nat) (P : List ParkEntry) (A : Holes) (k : Nat) :=
  ∃ p G v, DirectFront T s P A p G v ∧ v.length ≤ (rearPoints T s A).length ∧
    cost T.cutTree.distance p + cost T.cutTree.distance (G.map Event.pair) +
      lockedPrice T s A v.length + weight (T.cutTree.distance (T.par s)) v ≤ k

theorem direct_lower {k} (vs : T.valid s) (ne : s≠T.root) (va : ValidHoles T.cutTree A)
    (parks : ValidParks T.cutTree (ascent T s) (T.dep s) 0 P)
    (route : ExactRoute T.cutTree (ascent T s) (T.dep s) P A k) :
    DirectBudget T s P A k := by
  obtain ⟨p,L,h,nd,fee⟩ := route
  let low := fun e : Event => decide (level T s e.source=0)
  let E := L.filter low
  let G := L.filter (fun e => !low e)
  have perm : (E++G).Perm L := List.filter_append_perm low L
  have pos : ∀ z, Tasks T s P z → 0<level T s z :=
    fun _ ht => task_vertex_positive (ascent_spine vs) parks ht
  have rear : ∀ e∈E, e∈L ∧ level T s e.source=0 := by simp [E,low]
  have front : ∀ e∈G, e∈L ∧ 0<level T s e.source := by
    intro e he
    simp [G,low] at he
    exact ⟨he.1,by omega⟩
  have sub : E.map Event.source ⊆ rearPoints T s A := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    obtain ⟨mem,g⟩ := rear e he
    exact (rear_points vs ne va).mpr
      ⟨((h.releaseSource e mem).resolve_right (fun t => Nat.ne_of_gt (pos _ t) g)).1,g⟩
  have uniq : (E.map Event.source).Nodup := h.releaseDistinct.sublist (List.filter_sublist.map _)
  let f := T.cutTree.distance s
  have sort := nearest_perm f (rearPoints T s A)
  have ns := sort.nodup_iff.mpr (List.filter_sublist.nodup T.nd)
  have le := prefix_minimal (nearest_order _ _) ns uniq (fun _ hz => sort.mem_iff.mpr (sub hz))
  have size := (split_subset uniq (List.filter_sublist.nodup T.nd) sub).length_eq
  have eq := locked_cost vs ne (E:=E) fun e he =>
    ⟨(rear e he).2,pos _ (h.releaseTarget e (rear e he).1)⟩
  have dp : (dst p ++ (E.map Event.target ++ G.map Event.target)).Perm
      (dst p ++ L.map Event.target) := by
    simpa only [List.map_append] using (perm.map Event.target).append_left (dst p)
  refine ⟨p,G,E.map Event.target,⟨h.srcDistinct,h.initialReady,h.initialFront,h.initialTasks,
    h.releaseDistinct.sublist (List.filter_sublist.map _),?_,fun e he => h.releaseTarget e (front e he).1,
    fun e he => h.releaseEpoch e (front e he).1,fun e he => h.intervening e (front e he).1,
    ?_,?_,dp.nodup_iff.mpr nd⟩,?_,?_⟩
  · intro e he
    exact (h.releaseSource e (front e he).1).resolve_left (fun g => g.2 (front e he).2)
  · intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    obtain ⟨mem,g⟩ := rear e he
    obtain ⟨r,hr,lo,hi⟩ := h.intervening e mem
    change level T s e.source < r at lo
    exact ⟨h.releaseTarget e mem,r,hr,by omega,hi⟩
  · intro z hz
    apply dp.mem_iff.mpr
    rcases h.assigned z hz with m|⟨e,he,g⟩
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨e,he,g⟩)
  · rw [List.length_append,List.length_map] at size
    rw [List.length_map]
    unfold rearPoints points
    omega
  · rw [← cost_perm _ (perm.map Event.pair),List.map_append,cost_append,eq] at fee
    rw [lockedPrice,List.length_map]
    rw [List.length_map] at le
    unfold f at le
    omega

#print axioms direct_lower

theorem direct_upper {k} (vs : T.valid s) (ne : s≠T.root) (va : ValidHoles T.cutTree A)
    (parks : ValidParks T.cutTree (ascent T s) (T.dep s) 0 P)
    (budget : DirectBudget T s P A k) :
    ExactRoute T.cutTree (ascent T s) (T.dep s) P A k := by
  obtain ⟨p,G,v,h,size,fee⟩ := budget
  let f := T.cutTree.distance s
  let l := (nearest f (rearPoints T s A)).take v.length
  have sort := nearest_perm f (rearPoints T s A)
  have len : l.length=v.length := by
    unfold l
    rw [List.length_take,sort.length_eq,Nat.min_eq_left size]
  have pos : ∀ z, Tasks T s P z → 0<level T s z :=
    fun _ ht => task_vertex_positive (ascent_spine vs) parks ht
  obtain ⟨E,hs,ht,hepoch⟩ := pair_events len (lastEpoch (layers P) 0+1)
  have rear : ∀ e∈E, A e.source=true ∧ level T s e.source=0 := by
    intro e he
    have mem : e.source∈E.map Event.source := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [hs] at mem
    exact (rear_points vs ne va).mp (sort.subset (List.take_subset _ _ mem))
  have target : ∀ e∈E, Tasks T s P e.target ∧ Delayed T s P e.target := by
    intro e he
    apply h.locked
    rw [← ht]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have distinct : DistinctSources (E++G) := by
    rw [DistinctSources,List.map_append,hs,List.Nodup,List.pairwise_append]
    refine ⟨(List.take_sublist _ _).nodup (sort.nodup_iff.mpr (List.filter_sublist.nodup T.nd)),
      h.releases,?_⟩
    intro i hi j hj eq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    have zero := ((rear_points vs ne va).mp (sort.subset (List.take_subset _ _ hi))).2
    exact Nat.ne_of_gt (pos _ (h.fromTask e he)) (eq ▸ zero)
  have uniq : (dst p ++ (E++G).map Event.target).Nodup := by
    rw [List.map_append,ht]
    exact h.unique
  refine ⟨p,E++G,⟨h.srcDistinct,(List.pairwise_append.mp h.unique).1,h.ready,h.front,h.initialTasks,
    distinct,?_,?_,?_,?_,?_⟩,uniq,?_⟩
  · intro z hz
    rcases List.mem_append.mp (h.cover z hz) with g|g
    · exact .inl g
    right
    rw [← ht,← List.map_append] at g
    exact List.mem_map.mp g
  · intro e he
    rcases List.mem_append.mp he with g|g
    · have a := rear e g
      exact .inl ⟨a.1,fun gt => Nat.ne_of_gt gt a.2⟩
    · exact .inr (h.fromTask e g)
  · intro e he
    exact (List.mem_append.mp he).elim (fun g => (target e g).1) (h.toTask e)
  · intro e he
    rcases List.mem_append.mp he with g|g
    · change e.epoch=lastEpoch (layers P) (level T s e.source)+1
      rw [(rear e g).2,hepoch e g]
    · exact h.epoch e g
  · intro e he
    rcases List.mem_append.mp he with g|g
    · obtain ⟨r,hr,lo,hi⟩ := (target e g).2
      exact ⟨r,hr,by change level T s e.source < r; rwa [(rear e g).2],hi⟩
    · exact h.between e g
  · have bill := locked_cost vs ne (E:=E) fun e he =>
      ⟨(rear e he).2,pos _ (target e he).1⟩
    have count : E.length=v.length := by rw [← ht,List.length_map]
    rw [List.map_append,cost_append,bill,hs,ht,count]
    unfold lockedPrice at fee
    unfold l f
    omega

theorem direct_locked_iff {k} (vs : T.valid s) (ne : s≠T.root) (va : ValidHoles T.cutTree A)
    (parks : ValidParks T.cutTree (ascent T s) (T.dep s) 0 P) :
    ExactRoute T.cutTree (ascent T s) (T.dep s) P A k ↔ DirectBudget T s P A k :=
  ⟨direct_lower vs ne va parks,direct_upper vs ne va parks⟩

#print axioms direct_upper
#print axioms direct_locked_iff

end P2775Temporal
