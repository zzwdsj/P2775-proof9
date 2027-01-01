import ForkTransport
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual
variable {T : RootedTree}
variable {u a z : Nat} {P : List ParkEntry} {E H : Holes} {b : PairList Nat} {G : List Event}

def hold (u a : Nat) (e : Pair) := decide (e.1=u ∨ e.1=a)
def late (u a : Nat) (b : PairList Nat) := b.filter (hold u a)
def early (u a : Nat) (b : PairList Nat) := b.filter (fun e => !hold u a e)

theorem early_late (u a : Nat) (b : PairList Nat) :
    (early u a b ++ late u a b).Perm b :=
  List.perm_append_comm.trans (List.filter_append_perm _ _)


def defer (P : List ParkEntry) (u z : Nat) (e : Pair) : Event :=
  ⟨if e.1=u then u else z,e.2,lastEpoch (layers P) 0+1⟩

theorem deferred_data (S : SplitRoute T u P E a b G)
    (vu : T.valid u) (ne : u≠T.root) (ve : ValidHoles T.cutTree E)
    (ca : Child T.par T.root u a) (vz : T.valid z) (cz : Child T.par T.root u z)
    (vp : ValidParks T.cutTree (ascent T u) (T.dep u) 0 P)
    (hu : H u=true) (hz : H z=true) (e : Pair) (he : e∈late u a b) :
    let j := defer P u z e
    H j.source=true ∧ level T u j.source=0 ∧ Tasks T u P j.target ∧
      Delayed T u P j.target ∧ T.cutTree.distance j.source j.target =
        T.cutTree.distance e.1 e.2 := by
  obtain ⟨mem,held⟩ := List.mem_filter.mp he
  have h : e.1=u ∨ e.1=a := of_decide_eq_true held
  obtain ⟨task,wait⟩ := S.rule e mem
  have pos := task_vertex_positive (ascent_spine vu) vp task
  obtain ⟨zero,dz⟩ := child_metric vu ne vz cz
  have uz : level T u u=0 := spine_project (ascent_spine vu) (Nat.zero_le _)
  by_cases eq : e.1=u
  · simpa only [defer,eq,if_true] using
      (show H u=true ∧ level T u u=0 ∧ Tasks T u P e.2 ∧ Delayed T u P e.2 ∧
        T.cutTree.distance u e.2 = T.cutTree.distance u e.2 from ⟨hu,uz,task,wait h,rfl⟩)
  have ea := h.resolve_left eq
  have va : T.valid a := ve a (S.ready a (List.mem_map.mpr ⟨e,mem,ea⟩))
  have da := (child_metric vu ne va ca).2
  simp only [defer,if_neg eq]
  exact ⟨hz,zero,task,wait h,by rw [ea,dz _ pos,da _ pos]⟩


theorem remap_cost (d : Nat → Nat → Nat) (p : PairList Nat) (f : Pair → Pair)
    (price : ∀ e∈p, d (f e).1 (f e).2=d e.1 e.2) :
    cost d (p.map f)=cost d p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have eq := price e (.head _)
    have tail := ih (fun x hx => price x (.tail _ hx))
    obtain ⟨x,y⟩ := e
    simp only [List.map_cons]
    generalize f (x,y) = v at eq ⊢
    cases v
    rw [cost,cost,tail,eq]


theorem defer_distinct (S : SplitRoute T u P E a b G) (nz : z≠u) :
    DistinctSources ((late u a b).map (defer P u z)) := by
  have nd : (src (late u a b)).Nodup := S.distinct.sublist (List.filter_sublist.map _)
  rw [src,List.Nodup,List.pairwise_map] at nd
  rw [DistinctSources,List.map_map,List.Nodup,List.pairwise_map]
  apply nd.imp_of_mem
  intro x y hx hy neq
  have xx : x.1=u ∨ x.1=a := of_decide_eq_true (List.mem_filter.mp hx).2
  have yy : y.1=u ∨ y.1=a := of_decide_eq_true (List.mem_filter.mp hy).2
  simp only [Function.comp_apply,defer]
  split <;> split <;> simp_all [Ne.symm nz]



theorem resume_suffix (S : SplitRoute T u P E a b G)
    (vu : T.valid u) (ne : u≠T.root) (ve : ValidHoles T.cutTree E)
    (ca : Child T.par T.root u a) (cz : Child T.par T.root u z)
    (vp : ValidParks T.cutTree (ascent T u) (T.dep u) 0 P)
    (vh : ValidHoles T.cutTree H) (hu : H u=true) (hz : H z=true)
    (done : ∀ v∈dst (early u a b), H v=true) :
    ExactRoute T.cutTree (ascent T u) (T.dep u) P H
      (cost T.cutTree.distance (late u a b) + cost T.cutTree.distance (G.map Event.pair)) := by
  let I := dst (early u a b)
  let D := (late u a b).map (defer P u z)
  have vz : T.valid z := vh z hz
  have data := deferred_data S vu ne ve ca vz cz vp hu hz
  have facts : ∀ e∈D, H e.source=true ∧ level T u e.source=0 ∧ Tasks T u P e.target ∧
      Delayed T u P e.target ∧ e.epoch=lastEpoch (layers P) 0+1 := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨f,h,t,r,_⟩ := data x hx
    exact ⟨f,h,t,r,rfl⟩
  have ti : ∀ x∈I, Tasks T u P x := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact (S.rule e (List.mem_filter.mp he).1).1
  have pos : ∀ v, Tasks T u P v → 0<level T u v :=
    fun _ h => task_vertex_positive (ascent_spine vu) vp h
  have perm : (I ++ (D++G).map Event.target).Perm (dst b ++ G.map Event.target) := by
    have hp := ((early_late u a b).map Prod.snd).append_right (G.map Event.target)
    simpa [I,D,dst,List.map_map,Function.comp_def,defer,List.append_assoc] using hp
  have nd := perm.nodup_iff.mpr S.unique
  have ni : I.Nodup := (List.pairwise_append.mp nd).1
  have price : cost T.cutTree.distance (D.map Event.pair) =
      cost T.cutTree.distance (late u a b) := by
    unfold D
    rw [List.map_map]
    exact remap_cost _ _ _ (fun x hx => (data x hx).2.2.2.2)
  refine ⟨identity I,D++G,?_,by rw [identity_dst]; exact nd,?_⟩
  · constructor
    · rwa [identity_src]
    · rwa [identity_dst]
    · rw [identity_src]; exact done
    · rw [identity_src]; exact fun x h => pos x (ti x h)
    · rw [identity_dst]; exact ti
    · rw [DistinctSources,List.map_append,List.Nodup,List.pairwise_append]
      refine ⟨defer_distinct S (CutTree.edge_ne (child_edge T vu vz cz)).symm,S.releases,?_⟩
      intro x hx y hy eq
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hy
      have h0 := (facts e he).2.1
      rw [eq] at h0
      exact Nat.ne_of_gt (pos _ (S.fromTask g hg)) h0
    · rw [identity_dst]
      intro v hv
      exact (List.mem_append.mp (perm.mem_iff.mpr (S.cover v hv))).imp_right List.mem_map.mp
    · intro e he
      rcases List.mem_append.mp he with h|h
      · have f := facts e h
        exact .inl ⟨f.1,Nat.not_lt.mpr (Nat.le_of_eq f.2.1)⟩
      exact .inr (S.fromTask e h)
    · intro e he
      exact (List.mem_append.mp he).elim (fun h => (facts e h).2.2.1) (S.toTask e)
    · intro e he
      rcases List.mem_append.mp he with h|h
      · change e.epoch=lastEpoch (layers P) (level T u e.source)+1
        rw [(facts e h).2.1]; exact (facts e h).2.2.2.2
      exact S.epoch e h
    · intro e he
      rcases List.mem_append.mp he with h|h
      · change ∃ r∈layers P, level T u e.source<r ∧ r<level T u e.target
        rw [(facts e h).2.1]; exact (facts e h).2.2.2.1
      exact S.between e h
  · rw [List.map_append,cost_append,price,identity_cost T.cutTree.distance (dist_diag T.cutTree.cuts),Nat.zero_add]
    exact Nat.le_refl _

#print axioms resume_suffix
end P2775Temporal

