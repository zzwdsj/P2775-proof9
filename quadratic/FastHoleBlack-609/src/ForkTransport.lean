import SupplySwap
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual
variable {T : RootedTree}

open P2775Local
variable {u a : Nat} {P : List ParkEntry}

def level (T : RootedTree) (u x : Nat) :=
  project T.cutTree.cuts u (ascent T u (T.dep u)) x

def Tasks (T : RootedTree) (u : Nat) (P : List ParkEntry) (v : Nat) :=
  v ∈ taskVertices (ascent T u) (T.dep u) P

def Delayed (T : RootedTree) (u : Nat) (P : List ParkEntry) (v : Nat) :=
  ∃ r∈layers P, 0<r ∧ r<level T u v

theorem child_metric (vu : T.valid u) (ne : u≠T.root)
    (va : T.valid a) (ca : Child T.par T.root u a) :
    level T u a=0 ∧ ∀ v, 0<level T u v →
      T.cutTree.distance a v=1+T.cutTree.distance u v := by
  have sp := ascent_spine vu
  have du := T.depth_step _ vu ne
  have edge := child_edge T vu va ca
  have ep : T.cutTree.edge u (T.par u) := spine_edge sp (i:=0) (by omega)
  have dis := branch_disjoint T.cutTree.compatible edge.2.2 ep.2.2
    (sep_valid (T:=T.cutTree) va ep.2.1 (child_not_parent T vu va ne ca))
  have proj : ∀ v, 0<level T u v → Branch T.cutTree.cuts u (T.par u) v :=
    fun v h => (projection_branch sp (j:=1) (by omega) (by omega) v).mp h
  constructor
  · exact Nat.eq_zero_of_not_pos (fun h => dis a (branch_self edge.2.2) (proj a h))
  · intro v h
    have eq := branch_distance T.cutTree.compatible edge.2.2 (branch_self edge.2.2)
      (fun hb => dis v hb (proj v h))
    rw [edge.2.2] at eq
    exact eq


variable {w : World} {o : Nat} {l : List Nat}

theorem Crossing.transport (W : Crossing T w o l) (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) :
    ∃ p, (src p).Nodup ∧ (dst p).Nodup ∧ holeSet (src p)=W.E ∧ holeSet (dst p)=W.F ∧
      cost T.cutTree.distance p ≤ W.j ∧ ∀ z, W.E z=true → W.F z=true → (z,z)∈p := by
  have ve := (primitive_valid_final W.pre hr valid).2
  obtain ⟨L,nd,eq⟩ := holes_list T W.E ve
  obtain ⟨R,p,nr,er,s,t,b⟩ := matching_of_plan (dist_diag T.cutTree.cuts)
    (dist_triangle T.cutTree.cuts) W.inner.counted L nd eq
  obtain ⟨q,sq,tq,bq,f⟩ := fix_shared (dist_diag T.cutTree.cuts)
    (dist_triangle T.cutTree.cuts) p L
  have xs := sq.symm.trans s
  have yt := tq.symm.trans t
  refine ⟨q,xs.nodup_iff.mpr nd,yt.nodup_iff.mpr nr,(holeSet_perm xs).trans eq,
    (holeSet_perm yt).trans er,Nat.le_trans bq b,?_⟩
  intro z he hf
  have hz := (holeSet_true L z).mp (eq.symm ▸ he)
  exact f z hz (s.mem_iff.mpr hz) (t.mem_iff.mpr ((holeSet_true R z).mp (by rw [er]; exact hf)))


-- Only positive-layer task releases stay in G. All initial supplies
-- (including postponed ones) are recorded in b.
structure SplitRoute (T : RootedTree) (u : Nat) (P : List ParkEntry)
    (F : Holes) (c : Nat) (b : PairList Nat) (G : List Event) : Prop where
  distinct : (src b).Nodup
  ready : ∀ x∈src b, F x=true
  rule : Allows (SupplyRule (Tasks T u P) (Delayed T u P) u c) b
  releases : DistinctSources G
  fromTask : ∀ e∈G, Tasks T u P e.source
  toTask : ∀ e∈G, Tasks T u P e.target
  epoch : ∀ e∈G, e.epoch=lastEpoch (layers P) (level T u e.source)+1
  between : ∀ e∈G, ∃ r∈layers P, level T u e.source<r ∧ r<level T u e.target
  cover : ∀ v, Tasks T u P v → v∈dst b ++ G.map Event.target
  unique : (dst b ++ G.map Event.target).Nodup

theorem split_initial {F k c} (vu : T.valid u)
    (vp : ValidParks T.cutTree (ascent T u) (T.dep u) 0 P)
    (zero : level T u c=0)
    (route : ExactRoute T.cutTree (ascent T u) (T.dep u) P F k) :
    ∃ b G, SplitRoute T u P F c b G ∧
      cost T.cutTree.distance b + cost T.cutTree.distance (G.map Event.pair) ≤ k := by
  obtain ⟨p,L,A,nd,budget⟩ := route
  let back := fun e : Event => decide (level T u e.source = 0)
  let H := L.filter back
  let G := L.filter (fun e => !back e)
  let b := p ++ H.map Event.pair
  have perm : (H++G).Perm L := List.filter_append_perm back L
  have pos : ∀ v, Tasks T u P v → 0<level T u v :=
    fun _ h => task_vertex_positive (ascent_spine vu) vp h
  have rear : ∀ e∈H, e∈L ∧ level T u e.source=0 := by simp [H,back]
  have front : ∀ e∈G, e∈L ∧ 0<level T u e.source := by
    intro e he
    simp [G,back] at he
    exact ⟨he.1,by omega⟩
  have srcH : ∀ x∈H.map Event.source, F x=true ∧ level T u x=0 := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨mem,h⟩ := rear e he
    exact ⟨((A.releaseSource e mem).resolve_right (fun t =>
      Nat.ne_of_gt (pos _ t) h)).1,h⟩
  have sb : src b=src p ++ H.map Event.source := by
    simp [src,b,List.map_map,Function.comp_def,Event.pair]
  have db : (dst b ++ G.map Event.target).Perm (dst p ++ L.map Event.target) := by
    have h := (perm.map Event.target).append_left (dst p)
    simpa [dst,b,List.map_map,Function.comp_def,Event.pair,List.append_assoc] using h
  have hs : (H.map Event.source).Nodup :=
    A.releaseDistinct.sublist (List.filter_sublist.map _)
  have fp : ∀ x∈src p, 0<level T u x := A.initialFront
  have uz : level T u u=0 := spine_project (ascent_spine vu) (Nat.zero_le _)
  refine ⟨b,G,⟨?_,?_,?_,A.releaseDistinct.sublist (List.filter_sublist.map _),?_,
    fun e h => A.releaseTarget e (front e h).1,fun e h => A.releaseEpoch e (front e h).1,
    fun e h => A.intervening e (front e h).1,?_,db.nodup_iff.mpr nd⟩,?_⟩
  · rw [sb,List.Nodup,List.pairwise_append]
    exact ⟨A.srcDistinct,hs,fun x hx y hy eq =>
      Nat.ne_of_gt (fp x hx) (eq.symm ▸ (srcH y hy).2)⟩
  · rw [sb]
    intro x hx
    exact (List.mem_append.mp hx).elim (A.initialReady x) (fun h => (srcH x h).1)
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · have hp := fp z.1 (List.mem_map.mpr ⟨z,h,rfl⟩)
      refine ⟨A.initialTasks _ (List.mem_map.mpr ⟨z,h,rfl⟩),?_⟩
      rintro (eq|eq) <;> rw [eq] at hp <;> omega
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      obtain ⟨mem,h0⟩ := rear e he
      obtain ⟨r,hr,lo,hi⟩ := A.intervening e mem
      change level T u e.source<r at lo
      exact ⟨A.releaseTarget e mem,fun _ => ⟨r,hr,by omega,hi⟩⟩
  · intro e h
    obtain ⟨mem,gt⟩ := front e h
    exact (A.releaseSource e mem).resolve_left (fun ht => ht.2 gt)
  · intro v hv
    apply db.mem_iff.mpr
    rcases A.assigned v hv with m|⟨e,he,et⟩
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e,he,et⟩)
  · rw [← cost_perm _ (perm.map Event.pair),List.map_append,cost_append] at budget
    unfold b
    rw [cost_append,Nat.add_assoc]
    exact budget


theorem Crossing.relax (W : Crossing T w o l) (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) :
    ∃ b G, SplitRoute T W.u W.P W.E W.a b G ∧
      cost T.cutTree.distance b + cost T.cutTree.distance (G.map Event.pair) ≤ W.j+W.k := by
  have ve := (primitive_valid_final W.pre hr valid).2
  have vf := (primitive_valid_final W.inner W.vu ve).2
  have ne := (approach_end W.approach).2
  have va : T.valid W.a := ve _ W.entrance.2.2
  have vc : T.valid W.c := vf _ W.exit.1
  obtain ⟨_,da⟩ := child_metric W.vu ne va W.ca
  obtain ⟨cz,dc⟩ := child_metric W.vu ne vc W.cc
  have same : ∀ v, Tasks T W.u W.P v → T.cutTree.distance W.a v=T.cutTree.distance W.c v := by
    intro v h
    have pv := task_vertex_positive (ascent_spine W.vu) W.parks h
    exact (da v pv).trans (dc v pv).symm
  obtain ⟨p,np,nd,ep,fp,bp,_⟩ := W.transport hr valid
  obtain ⟨b,G,S,fee⟩ := split_initial W.vu W.parks cz W.assignment
  have em : ∀ x, W.E x=true ↔ x∈src p := by rw [← ep]; exact holeSet_true _
  have fm : ∀ x, W.F x=true ↔ x∈dst p := by rw [← fp]; exact holeSet_true _
  obtain ⟨q,nq,sq,dq,oq,bq⟩ := pullback_supply (dist_diag T.cutTree.cuts)
    (dist_triangle T.cutTree.cuts) same (CutTree.edge_ne (child_edge T W.vu va W.ca)).symm
    (CutTree.edge_ne (child_edge T W.vu vc W.cc)).symm p np nd
    ((em _).mp W.entrance.2.1) ((fm _).mp W.exit.2.1) ((em _).mp W.entrance.2.2)
    ((fm _).mp W.exit.1) b S.distinct (fun x h => (fm _).mp (S.ready x h)) S.rule
  change cost T.cutTree.distance q ≤ cost T.cutTree.distance p + cost T.cutTree.distance b at bq
  have targets := dq.append_right (G.map Event.target)
  exact ⟨q,G,⟨nq,fun x h => (em _).mpr (sq x h),oq,S.releases,S.fromTask,S.toTask,
    S.epoch,S.between,fun v h => targets.mem_iff.mpr (S.cover v h),
    targets.nodup_iff.mpr S.unique⟩,by omega⟩

#print axioms child_metric
#print axioms Crossing.transport
#print axioms split_initial
#print axioms Crossing.relax
end P2775Temporal

