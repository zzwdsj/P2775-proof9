import RouteSufficiency
import DegreeTwo

namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Local

namespace ChainJoin
variable {d : Nat → Nat → Nat} {f : Nat → Nat} {L : List Nat}

def Timely (f : Nat → Nat) (L : List Nat) (e : Event) : Prop :=
  e.epoch = lastEpoch L (f e.source) + 1 ∧ ∃ r ∈ L, f e.source < r ∧ r < f e.target

def Windows (f : Nat → Nat) (L : List Nat) (t : TaskWindow) : Prop :=
  t.first = firstEpoch L (f t.vertex)+1 ∧ t.last = lastEpoch L (f t.vertex)+1

-- All edges after the first supply are releases from the preceding task.
theorem tailEvents (d : Nat → Nat → Nat) (a : TaskWindow) (ts : List TaskWindow)
    (win : ∀ t ∈ a::ts, Windows f L t)
    (sep : (a::ts).Pairwise (fun p q => p.last < q.first))
    (nd : ((a::ts).map TaskWindow.vertex).Nodup) :
    ∃ E : List Event, E.map Event.target = ts.map TaskWindow.vertex ∧
      DistinctSources E ∧ (∀ e ∈ E, e.source ∈ (a::ts).map TaskWindow.vertex ∧ Timely f L e) ∧
      cost d (E.map Event.pair) = chainCost d a.vertex ts := by
  induction ts generalizing a with
  | nil => exact ⟨[],rfl,by simp [DistinctSources],by simp,rfl⟩
  | cons b ts ih =>
    obtain ⟨hsep,st⟩ := List.pairwise_cons.mp sep
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨E,tar,dis,srcs,price⟩ := ih b (fun t h => win t (List.mem_cons_of_mem _ h)) st nt
    have ab := hsep b (by simp)
    rw [(win a (by simp)).2,(win b (by simp)).1] at ab
    let e : Event := ⟨a.vertex,b.vertex,lastEpoch L (f a.vertex)+1⟩
    refine ⟨e::E,by simp [e,tar],List.nodup_cons.mpr ⟨?_,dis⟩,?_,?_⟩
    · intro h
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
      change u.source = a.vertex at eq
      exact fresh (eq ▸ (srcs u hu).1)
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact ⟨by simp [e],rfl,strict_release_from_windows L (Nat.lt_of_succ_lt_succ ab)⟩
      · exact ⟨List.mem_cons_of_mem _ (srcs u h).1,(srcs u h).2⟩
    · simp [e,Event.pair,cost,chainCost] at price ⊢
      exact price


structure Pack (d : Nat → Nat → Nat) (f : Nat → Nat) (L : List Nat)
    (I D : Nat → Prop) (k : Nat) (p : PairList Nat) (E : List Event) : Prop where
  starts : (src p).Nodup
  init : ∀ x ∈ src p, I x ∧ 0 < f x
  releases : DistinctSources E
  rel : ∀ e ∈ E, ((I e.source ∧ ¬0 < f e.source) ∨ D e.source) ∧ Timely f L e
  unique : (dst p ++ E.map Event.target).Nodup
  cover : ∀ x, x ∈ dst p ++ E.map Event.target ↔ D x
  price : cost d p + cost d (E.map Event.pair) = k

theorem one (d : Nat → Nat → Nat) (s : Nat) (ts : List TaskWindow)
    (win : ∀ t ∈ ts, Windows f L t)
    (pos : ∀ x ∈ ts.map TaskWindow.vertex, 0 < f x)
    (rear : ∀ t ∈ ts, ¬0 < f s → ∃ r ∈ L, 0 < r ∧ r < f t.vertex)
    (sep : ts.Pairwise (fun p q => p.last < q.first))
    (nd : (ts.map TaskWindow.vertex).Nodup) :
    ∃ p E, Pack d f L (fun x => x=s) (fun x => x ∈ ts.map TaskWindow.vertex)
      (chainCost d s ts) p E := by
  cases ts with
  | nil => exact ⟨[],[],by constructor <;> simp [src,dst,DistinctSources,cost,chainCost]⟩
  | cons a ts =>
    obtain ⟨E,tar,dis,info,price⟩ := tailEvents d a ts win sep nd
    by_cases front : 0 < f s
    · refine ⟨[(s,a.vertex)],E,by simp [src],by simp [src,front],dis,
        fun e h => ⟨Or.inr (info e h).1,(info e h).2⟩,?_,?_,?_⟩
      · simpa [dst,tar] using nd
      · simp [dst,tar]
      · simp [cost,price,chainCost]
    · let u : Event := ⟨s,a.vertex,lastEpoch L (f s)+1⟩
      refine ⟨[],u::E,by simp [src],by simp [src],List.nodup_cons.mpr ⟨?_,dis⟩,?_,?_,?_,?_⟩
      · intro h
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
        exact front (eq ▸ pos v.source (info v hv).1 : 0 < f u.source)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|h
        · obtain ⟨r,hr,lo,hi⟩ := rear a (by simp) front
          exact ⟨Or.inl ⟨rfl,front⟩,rfl,r,hr,by change f s < r; omega,hi⟩
        · exact ⟨Or.inr (info v h).1,(info v h).2⟩
      · simpa [dst,u,tar] using nd
      · simp [dst,u,tar]
      · change 0 + (d s a.vertex + cost d (E.map Event.pair)) = _
        rw [price,Nat.zero_add,chainCost]

theorem join {I J D F U V : Nat → Prop} {k m p q E G}
    (a : Pack d f L I D k p E) (b : Pack d f L J F m q G)
    (di : ∀ x, I x → J x → False) (dt : ∀ x, D x → F x → False)
    (pos : ∀ x, V x → 0 < f x)
    (ui : ∀ x, U x ↔ I x ∨ J x) (vt : ∀ x, V x ↔ D x ∨ F x) :
    Pack d f L U V (k+m) (p++q) (E++G) := by
  have perm : (dst (p++q) ++ (E++G).map Event.target).Perm
      ((dst p ++ E.map Event.target) ++ (dst q ++ G.map Event.target)) := by
    have h : (dst q ++ E.map Event.target).Perm (E.map Event.target ++ dst q) :=
      List.perm_append_comm
    simpa only [dst,List.map_append,List.append_assoc] using
      (h.append_right (G.map Event.target)).append_left (dst p)
  constructor
  · rw [show src (p++q)=src p++src q by simp [src]]
    refine nodup_append_iff.mpr ⟨a.starts,b.starts,?_⟩
    rintro x hx y hy rfl
    exact di x (a.init x hx).1 (b.init x hy).1
  · intro x hx
    rw [show src (p++q)=src p++src q by simp [src]] at hx
    rw [ui]
    rcases List.mem_append.mp hx with h|h
    · exact ⟨Or.inl (a.init x h).1,(a.init x h).2⟩
    · exact ⟨Or.inr (b.init x h).1,(b.init x h).2⟩
  · unfold DistinctSources
    rw [List.map_append]
    refine nodup_append_iff.mpr ⟨a.releases,b.releases,?_⟩
    rintro x hx y hy rfl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp hy
    have hb := (b.rel g hg).1
    rw [eq] at hb
    rcases (a.rel e he).1 with ia|da <;> rcases hb with ib|db
    · exact di _ ia.1 ib.1
    · exact ia.2 (pos _ ((vt _).mpr (.inr db)))
    · exact ib.2 (pos _ ((vt _).mpr (.inl da)))
    · exact dt _ da db
  · intro e he
    rw [ui,vt]
    rcases List.mem_append.mp he with h|h
    · obtain ⟨h1,h2⟩ := a.rel e h
      exact ⟨h1.imp (fun w => ⟨Or.inl w.1,w.2⟩) Or.inl,h2⟩
    · obtain ⟨h1,h2⟩ := b.rel e h
      exact ⟨h1.imp (fun w => ⟨Or.inr w.1,w.2⟩) Or.inr,h2⟩
  · apply perm.nodup_iff.mpr
    refine nodup_append_iff.mpr ⟨a.unique,b.unique,?_⟩
    rintro x hx y hy rfl
    exact dt x ((a.cover x).mp hx) ((b.cover x).mp hy)
  · intro x
    rw [perm.mem_iff,List.mem_append,a.cover,b.cover,vt]
  · rw [List.map_append,cost_append,cost_append,← a.price,← b.price]
    omega



theorem collect {n N : Nat} {H : History d n N} {tasks obstacle}
    (C : LabelTaskChains H tasks obstacle)
    (win : ∀ t ∈ tasks, Windows f L t)
    (pos : ∀ t ∈ tasks, 0 < f t.vertex)
    (rear : ∀ t ∈ tasks, ¬0 < f (H.at 0 (C.tag t)) → ∃ r ∈ L, 0 < r ∧ r < f t.vertex)
    (m : Nat) (hm : m ≤ N) :
    ∃ p E, Pack d f L (fun x => ∃ i < m, x = H.at 0 i)
      (fun x => ∃ t ∈ tasks, t.vertex = x ∧ C.tag t < m)
      (sumN m (fun i => chainCost d (H.at 0 i) (labelTasks tasks C.tag i))) p E := by
  induction m with
  | zero => exact ⟨[],[],by constructor <;> simp [src,dst,DistinctSources,cost,sumN]⟩
  | succ m ih =>
    obtain ⟨p,E,a⟩ := ih (by omega)
    let ts := labelTasks tasks C.tag m
    have mem : ∀ t ∈ ts, t ∈ tasks ∧ C.tag t = m := fun _ h => labelTask_mem.mp h
    have nt : (ts.map TaskWindow.vertex).Nodup :=
      C.taskDistinct.sublist (List.filter_sublist.map _)
    obtain ⟨q,G,b⟩ := one (f:=f) (L:=L) d (H.at 0 m) ts
      (fun t h => win t (mem t h).1)
      (by
        intro x hx
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
        exact pos t (mem t ht).1)
      (by
        intro t ht
        have h := rear t (mem t ht).1
        rw [(mem t ht).2] at h
        exact h) (C.separated m) nt
    refine ⟨p++q,E++G,join a b ?_ ?_ ?_ ?_ ?_⟩
    · rintro x ⟨i,hi,rfl⟩ eq
      exact (Nat.ne_of_lt hi) (C.startDistinct i m (by omega) (by omega) eq)
    · rintro x ⟨t,ht,rfl,lt⟩ hx
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp hx
      have wu := win u (mem u hu).1
      have wt := win t ht
      have same : u=t := by
        unfold Windows at wu wt
        rw [eq] at wu
        have ef := wu.1.trans wt.1.symm
        have el := wu.2.trans wt.2.symm
        cases u
        cases t
        simp only at eq ef el
        subst_vars
        rfl
      rw [← same,(mem u hu).2] at lt
      exact Nat.lt_irrefl _ lt
    · rintro x ⟨t,ht,rfl,_⟩
      exact pos t ht
    · intro x
      constructor
      · rintro ⟨i,hi,hx⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
        · exact .inl ⟨i,h,hx⟩
        · exact .inr hx
      · rintro (⟨i,hi,hx⟩|hx)
        · exact ⟨i,by omega,hx⟩
        · exact ⟨m,by omega,hx⟩
    · intro x
      constructor
      · rintro ⟨t,ht,rfl,lt⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|h
        · exact .inl ⟨t,ht,rfl,h⟩
        · exact .inr (List.mem_map.mpr ⟨t,labelTask_mem.mpr ⟨ht,h⟩,rfl⟩)
      · rintro (⟨t,ht,rfl,lt⟩|hx)
        · exact ⟨t,ht,rfl,by omega⟩
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
          exact ⟨t,(mem t ht).1,rfl,by rw [(mem t ht).2]; omega⟩


end ChainJoin
open ChainJoin

theorem chains_to_assignment {T path n P} (sp : Spine T path n)
    (parks : ValidParks T path n 0 P) {a : Holes} {N n' obstacle}
    {H : History T.distance n' N}
    (C : LabelTaskChains H (routeTasks T.cuts path n P) obstacle)
    (init : holeSet (H.pos 0) = a)
    (rear : ∀ t ∈ routeTasks T.cuts path n P,
      ¬0 < project T.cuts (path 0) (path n) (H.at 0 (C.tag t)) →
      ∃ r ∈ layers P, 0 < r ∧ r < project T.cuts (path 0) (path n) t.vertex) :
    ∃ p E, RouteAssignment T path n P a p E ∧ (dst p ++ E.map Event.target).Nodup ∧
      cost T.distance p + cost T.distance (E.map Event.pair) =
        sumN N (fun i => chainCost T.distance (H.at 0 i)
          (labelTasks (routeTasks T.cuts path n P) C.tag i)) := by
  let f := project T.cuts (path 0) (path n)
  let ts := routeTasks T.cuts path n P
  have perm := routeTasks_perm T.cuts path n P
  have spec : ∀ t ∈ ts, Windows f (layers P) t ∧ t.vertex ∈ taskVertices path n P := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp ht)
    exact ⟨⟨rfl,rfl⟩,hx⟩
  obtain ⟨p,E,A⟩ := collect (f:=f) (L:=layers P) C (fun t h => (spec t h).1)
    (fun t h => task_vertex_positive sp parks (spec t h).2) rear N (Nat.le_refl _)
  have ready : ∀ x, (∃ i < N, x = H.at 0 i) → a x = true := by
    rintro x ⟨i,hi,rfl⟩
    rw [← init,holeSet_true]
    exact getD_mem _ _ _ (by rw [H.size 0 (by omega)]; exact hi)
  have dest : ∀ x, (∃ t ∈ ts, t.vertex = x ∧ C.tag t < N) ↔ x ∈ taskVertices path n P := by
    intro x
    constructor
    · rintro ⟨t,ht,rfl,_⟩
      exact (spec t ht).2
    · intro hx
      let t := taskWindow T.cuts (path 0) (path n) (layers P) x
      have ht : t ∈ ts := perm.mem_iff.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
      exact ⟨t,ht,rfl,(C.located t ht).1⟩
  have cover := fun x => (A.cover x).trans (dest x)
  refine ⟨p,E,?_,A.unique,A.price⟩
  refine ⟨A.starts,(nodup_append_iff.mp A.unique).1,
    fun x h => ready x (A.init x h).1,fun x h => (A.init x h).2,
    fun x h => (cover x).mp (List.mem_append_left _ h),A.releases,?_,?_,?_,
    fun e h => (A.rel e h).2.1,fun e h => (A.rel e h).2.2⟩
  · intro x h
    simpa only [List.mem_append,List.mem_map] using (cover x).mpr h
  · intro e h
    exact (A.rel e h).1.imp (fun w => ⟨ready _ w.1,w.2⟩) (dest _).mp
  · intro e h
    exact (cover _).mp (List.mem_append_right _ (List.mem_map.mpr ⟨e,h,rfl⟩))

#print axioms chains_to_assignment

-- The same exact-cover matching model on both sides of the construction.
def ExactRoute (T : CutTree) (path : Nat → Nat) (n : Nat) (P : List ParkEntry)
    (a : Holes) (limit : Nat) : Prop :=
  ∃ p E, RouteAssignment T path n P a p E ∧ (dst p ++ E.map Event.target).Nodup ∧
    cost T.distance p + cost T.distance (E.map Event.pair) ≤ limit

theorem route_budget_iff {T path n P} (sp : Spine T path n) (hn : 0<n)
    (parks : ValidParks T path n 0 P) (conn : Connected T)
    {a : Holes} (valid : ValidHoles T a) (free : a (path 0)=true)
    {xs : List Nat} (nd : xs.Nodup) (hx : holeSet xs=a) (limit : Nat) :
    (∃ b k, Primitive T k (routeWords path n P).flatten ⟨path 0,a⟩ ⟨path n,b⟩ ∧ k ≤ limit) ↔
      ExactRoute T path n P a limit := by
  constructor
  · rintro ⟨b,k,old,hk⟩
    obtain ⟨o,H,C,ho,h0,hr⟩ := necessary_route_chains sp hn parks old rfl rfl valid free xs nd hx
    obtain ⟨p,E,A,unique,eq⟩ := chains_to_assignment sp parks C (by rw [h0,hx]) hr
    exact ⟨p,E,A,unique,by rw [eq]; exact Nat.le_trans C.budget (Nat.le_trans ho hk)⟩
  · rintro ⟨p,E,A,_,hk⟩
    obtain ⟨b,k,run,h⟩ := sufficient_route_assignment sp hn parks conn a valid free p E A
    exact ⟨b,k,run,Nat.le_trans h hk⟩

#print axioms route_budget_iff


theorem rooted_route_iff {T : RootedTree} {path n P} (sp : Spine T.cutTree path n)
    (hn : 0<n) (parks : ValidParks T.cutTree path n 0 P)
    {a : Holes} (valid : ValidHoles T.cutTree a) (free : a (path 0)=true) (limit : Nat) :
    (∃ b k, Primitive T.cutTree k (routeWords path n P).flatten ⟨path 0,a⟩ ⟨path n,b⟩ ∧
      k ≤ limit) ↔ ExactRoute T.cutTree path n P a limit := by
  obtain ⟨xs,nd,hx⟩ := holes_list T a valid
  exact route_budget_iff sp hn parks (rooted_connected T) valid free nd hx limit

#print axioms rooted_route_iff
end P2775Temporal
