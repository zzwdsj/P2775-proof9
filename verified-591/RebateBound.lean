import PlanLayout
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}
variable {M R : PairList Nat} {u k X U V : List Nat} {F : List Wire} {b : List Supply} {c : Nat}

def entitled (e : Receipt) :=
  decide (e.pick.stop=1 ∧ 0<e.pick.m ∧ e.pick.x<1+e.pick.stop)
def discount (T : RootedTree) (s : Nat) (b : Nat×Nat) :=
  decide (level T s b.1=level T s b.2 ∧ 0<radial T s b.1 ∧ 0<radial T s b.2)

theorem saved_length (es : List Receipt) :
    (es.filter entitled).length=saved es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [saved,List.map_cons,List.sum_cons] at ih ⊢
    rw [List.filter_cons]
    simp only [entitled,decide_eq_true_eq]
    split <;> simp [ih,Nat.add_comm]
#print axioms saved_length

theorem discount_cost (T : RootedTree) (s : Nat) (M : PairList Nat) :
    cost (rebate T s) M=2*(M.filter (discount T s)).length := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    obtain ⟨x,z⟩ := e
    rw [cost,ih,List.filter_cons]
    simp only [discount,decide_eq_true_eq,rebate]
    split <;> (try simp only [List.length_cons]) <;> omega
#print axioms discount_cost

theorem Layout.off_task (L : Layout T s A) (m : z∈L.Y) (pos : 0<radial T s z) :
    (level T s z,z)∈L.Q := by
  have task := (L.sch.cover.2 z).mp (List.mem_append_left _ m)
  refine (task_class L.vs L.sch.good task rfl).resolve_left ?_
  intro eq
  have zero := (center_level L.vs (level_cap L.vs z)).2
  rw [← eq] at zero
  omega
#print axioms Layout.off_task

theorem Layout.eligible (L : Layout T s A)
    (g : Replay T s A L.entry (rows T s A) es n) (fit : ∀ e∈es, L.Fit e)
    (source : x∈L.X) (target : z∈L.Y) (ix : level T s x=level T s z)
    (px : 0<radial T s x) (pz : 0<radial T s z) :
    level T s z∈(es.filter entitled).map (fun e => e.layer.idx) := by
  have mi : level T s z∈es.map (fun e => e.layer.idx) := by
    rw [g.indices]
    exact List.mem_range'_1.mpr ⟨L.axes.2.1 _ target,by have := level_cap L.vs z; omega⟩
  obtain ⟨e,me,eq⟩ := List.mem_map.mp mi
  have f := fit _ me
  refine List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨me,decide_eq_true ⟨?_,?_,?_⟩⟩,eq⟩
  · rw [f.stop,eq,stopAt]
    exact if_pos (List.mem_map.mpr ⟨_,L.off_task target pz,rfl⟩)
  · rw [f.side,eq]
    exact L.side_present source ix px
  · have pos : 0<atLevel (level T s) L.Y e.layer.idx :=
      List.countP_pos_iff.mpr ⟨z,target,decide_eq_true eq.symm⟩
    have count : atLevel (level T s) L.Y e.layer.idx+e.pick.x=1+e.pick.stop :=
      f.aligned.target
    omega
#print axioms Layout.eligible

theorem Layout.discount_bound (L : Layout T s A)
    (g : Replay T s A L.entry (rows T s A) es n) (fit : ∀ e∈es, L.Fit e)
    (source : src M ⊆ L.X) (target : (dst M).Perm L.Y) :
    cost (rebate T s) M≤2*saved es := by
  let D := M.filter (discount T s)
  let levels := (dst D).map (level T s)
  let avail := (es.filter entitled).map (fun e => e.layer.idx)
  have ty : dst D ⊆ L.Y := by
    intro z m
    exact target.mem_iff.mp ((List.filter_sublist.map Prod.snd).subset m)
  have park (z) (m : z∈dst D) : (level T s z,z)∈L.Q := by
    apply L.off_task (ty m)
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    exact (of_decide_eq_true (List.mem_filter.mp mb).2).2.2
  have nd : (dst D).Nodup := (List.filter_sublist.map Prod.snd).nodup
    (target.nodup_iff.mpr (nodup_append_iff.mp L.sch.cover.1).1)
  have np : (layers L.Q).Nodup := (layers_ordered L.sch.good).imp fun h => Nat.ne_of_lt h
  have nl : levels.Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro x y mx my ne eq
    apply ne
    exact congrArg Prod.snd (same_key (f:=Prod.fst) (l:=L.Q)
      (a:=(level T s x,x)) (b:=(level T s y,y)) np (park _ mx) (park _ my) eq)
  have na : avail.Nodup := (List.filter_sublist.map (fun e : Receipt => e.layer.idx)).nodup
    (by rw [g.indices]; exact List.nodup_range')
  have sub : levels ⊆ avail := by
    intro i mi
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mi
    have hz := ty mz
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mz
    obtain ⟨m,ok⟩ := List.mem_filter.mp mb
    obtain ⟨ix,px,pz⟩ := of_decide_eq_true ok
    exact L.eligible g fit (source (List.mem_map.mpr ⟨_,m,rfl⟩)) hz ix px pz
  have le := (split_subset nl na sub).length_eq
  rw [List.length_append] at le
  have dim : levels.length=D.length := by simp [levels,dst]
  have size : avail.length=saved es := by simp [avail,saved_length]
  rw [discount_cost]
  change 2*D.length≤_
  omega
#print axioms Layout.discount_bound


theorem Layout.rebates (L : Layout T s A)
    (g : Replay T s A L.entry (rows T s A) es n) (fit : ∀ e∈es, L.Fit e)
    (source : L.X=src M) (target : (dst M).Perm (List.replicate c (T.par s)++L.Y)) :
    cost (rebate T s) M≤2*saved es := by
  obtain ⟨X,N,_,pm,py⟩ := peel_anchors target
  have z : radial T s (T.par s)=0 :=
    (center_level L.vs (i:=1) (by have := T.depth_step _ L.vs L.ns; omega)).2
  have zero (W : List Nat) : cost (rebate T s) (anchors (T.par s) W)=0 := by
    induction W with
    | nil => rfl
    | cons x W ih =>
      change rebate T s x (T.par s)+cost (rebate T s) (anchors (T.par s) W)=0
      simp [ih,rebate,z]
  rw [cost_perm _ pm,cost_append,zero,Nat.zero_add]
  apply L.discount_bound g fit _ py
  intro x mx
  rw [source]
  apply (pm.map Prod.fst).mem_iff.mpr
  rw [List.map_append]
  exact List.mem_append_right _ mx
#print axioms Layout.rebates

end Scan
end P2775Temporal
