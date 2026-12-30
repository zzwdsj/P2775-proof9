import FrameLists
namespace P2775Temporal
open P2775Local P2775Tree P2775Concrete P2775Trace P2775Staged

def taskWindow (S : List Side) (s t : Nat) (P : List Nat) (x : Nat) : TaskWindow :=
  ⟨x,firstEpoch P (project S s t x)+1,lastEpoch P (project S s t x)+1,
    by have h:=epoch_duration P (project S s t x); omega⟩

def taskVertices (path : Nat→Nat) (n : Nat) (P : List ParkEntry) : List Nat :=
  mainRange path 0 n ++ P.map Prod.snd

def routeTasks (S : List Side) (path : Nat→Nat) (n : Nat) (P : List ParkEntry) : List TaskWindow :=
  ((taskVertices path n P).map (taskWindow S (path 0) (path n) (layers P))).mergeSort
    (fun x y=>x.first≤y.first)

theorem routeTasks_perm (S : List Side) (path : Nat→Nat) (n : Nat) (P : List ParkEntry) :
    (routeTasks S path n P).Perm ((taskVertices path n P).map (taskWindow S (path 0) (path n) (layers P))) :=
  List.mergeSort_perm _ _

theorem routeTasks_order (S : List Side) (path : Nat→Nat) (n : Nat) (P : List ParkEntry) :
    (routeTasks S path n P).Pairwise (fun p q=>p.first≤q.first) := by
  apply List.Pairwise.imp (fun {p q : TaskWindow} h=>of_decide_eq_true h)
  apply List.sorted_mergeSort
  · intro a b c h1 h2
    have ha : a.first≤b.first := of_decide_eq_true h1
    have hb : b.first≤c.first := of_decide_eq_true h2
    exact decide_eq_true (by omega)
  · intro a b
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    omega

theorem taskVertices_nodup {T path n P} (sp : Spine T path n)
    (parks : ValidParks T path n 0 P) :
    (taskVertices path n P).Nodup := by
  have mainND := (List.nodup_cons.mp (mainWalk_nodup sp 0 n (by omega))).2
  have sideND : (P.map Prod.snd).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ parks.2
    intro x y hx hy hlt hsame
    have h1 := parking_projection sp (parks.1 x hx).2
    have h2 := parking_projection sp (parks.1 y hy).2
    rw [hsame] at h1
    omega
  refine nodup_append_iff.mpr ⟨mainND,sideND,?_⟩
  intro x hx z hz
  rcases mainRange_mem.mp hx with ⟨i,hi,hin,rfl⟩
  rcases List.mem_map.mp hz with ⟨e,he,rfl⟩
  exact Ne.symm (park_off_spine sp (parks.1 e he).2 (by omega))

theorem routeTasks_nodup {T path n P} (sp : Spine T path n) (parks : ValidParks T path n 0 P) :
    ((routeTasks T.cuts path n P).map TaskWindow.vertex).Nodup := by
  have h := (routeTasks_perm T.cuts path n P).map TaskWindow.vertex
  have eq : (((taskVertices path n P).map (taskWindow T.cuts (path 0) (path n) (layers P))).map TaskWindow.vertex)
      =taskVertices path n P := by simp [List.map_map,Function.comp_def,taskWindow]
  rw [eq] at h
  exact h.nodup_iff.mpr (taskVertices_nodup sp parks)

theorem getD_map_inrange {A B : Type} (L : List A) (f : A→B) (a : A) (b : B) (i : Nat)
    (hi : i<L.length) : (L.map f).getD i b=f (L.getD i a) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.map_cons,List.getD_cons_succ]; exact ih i (by simp at hi;omega)

def routeWords (path : Nat→Nat) (n : Nat) (P : List ParkEntry) :=
  (frames n 0 none P).map (Frame.word path)

theorem routeWords_len (path : Nat→Nat) (n : Nat) (P : List ParkEntry) :
    (routeWords path n P).length=P.length+1 := by simp [routeWords,frames_len]

theorem snapshots_cover_tasks {T path n P} (sp : Spine T path n) (hn : 0<n)
    (parks : ValidParks T path n 0 P) {s : World} {o : Nat}
    (S : Snapshots T (routeWords path n P) s o) (hs : s.robot=path 0)
    {task : TaskWindow} (ht : task∈routeTasks T.cuts path n P) :
    task.last≤P.length+1 ∧ ∀ k, task.first≤k → k≤task.last → (S.state k).holes task.vertex=true := by
  have htask := (routeTasks_perm T.cuts path n P).mem_iff.mp ht
  rcases List.mem_map.mp htask with ⟨x,hx,rfl⟩
  let i := project T.cuts (path 0) (path n) x
  have hlen : lastEpoch (layers P) i≤P.length := by
    have hh := (List.filter_sublist : ((layers P).filter (·≤i)).Sublist (layers P)).length_le
    simpa [layers,lastEpoch] using hh
  refine ⟨by change lastEpoch (layers P) i+1≤P.length+1; omega,?_⟩
  intro k hlo hhi
  change firstEpoch (layers P) i+1≤k at hlo
  change k≤lastEpoch (layers P) i+1 at hhi
  let j := k-1
  have eq : j+1=k := by omega
  have hj : j<(routeWords path n P).length := by rw [routeWords_len]; omega
  have hf : j<(frames n 0 none P).length := by rw [frames_len]; omega
  have start := S.startAt j hj
  rw [hs] at start
  have start' := frames_starts sp 0 none P hn (show 0≤n from Nat.zero_le _) parks j hf
  change (path 0::((routeWords path n P).take j).flatten).getLast?=
    some (Frame.start path ((frames n 0 none P).getD j default)) at start'
  have sr := Option.some.inj (start.symm.trans start')
  have cover := S.covered j hj x
  rw [sr] at cover
  unfold routeWords at cover
  rw [getD_map_inrange _ _ default [] j hf] at cover
  rw [←eq]
  apply cover
  rcases List.mem_append.mp hx with hx|hx
  · rcases mainRange_mem.mp hx with ⟨u,hu,hun,he⟩
    subst x
    have eqi : i=u := spine_project sp (by omega)
    exact frame_center_lifetime sp 0 none P hn (show 0≤n from Nat.zero_le _) parks u j (by omega) (by omega)
      (by rw [←eqi]; omega) (by rw [←eqi]; omega) hf
  · rcases List.mem_map.mp hx with ⟨⟨r,z⟩,he,rfl⟩
    have eqi : i=r := parking_projection sp (parks.1 (r,z) he).2
    exact frame_park_lifetime sp 0 none P hn (show 0≤n from Nat.zero_le _) parks r z he j
      (by rw [←eqi]; omega) (by rw [←eqi]; omega) hf

-- Necessity from an arbitrary REAL route-following elementary plan
-- on the explicit spine with parks. The snapshots and labels are
-- constructed, not assumed. The cost of all label chains is no more
-- than the original obstacle cost, and rear holes cannot supply a
-- task without crossing a strict intervening park.
theorem necessary_route_chains {T path n P} (sp : Spine T path n) (hn : 0<n)
    (parks : ValidParks T path n 0 P) {o w t}
    (old : Primitive T o (routeWords path n P).flatten w t)
    (hw : w.robot=path 0) (ht : t.robot=path n)
    (valid : ValidHoles T w.holes) (free : w.holes w.robot=true)
    (xs : List Nat) (nd : xs.Nodup) (hx : holeSet xs=w.holes) :
    ∃ (obstacle : Nat→Nat) (H : History T.distance (P.length+1) xs.length)
      (C : LabelTaskChains H (routeTasks T.cuts path n P) obstacle),
      sumN (P.length+1) obstacle≤o ∧
      H.pos 0=xs ∧
      (∀ task∈routeTasks T.cuts path n P,
        ¬0<project T.cuts (path 0) (path n) (H.at 0 (C.tag task)) →
        ∃ r∈layers P, 0<r ∧ r<project T.cuts (path 0) (path n) task.vertex) := by
  have segs := frames_simple sp 0 none P hn (show 0≤n from Nat.zero_le _) parks
  have normalized := normalize_all_segments segs old hw ht (sp.valid 0 (by omega)) valid free
  rcases snapshots_of_normalized normalized (hw.symm ▸ sp.valid 0 (by omega)) with ⟨S⟩
  have len := routeWords_len path n P
  unfold routeWords at len
  have h0 : (S.state 0).robot=path 0 := by rw [S.start,hw]
  have h1 : (S.state 1).robot=path 0 := by
    have h := S.startAt 0 (by omega)
    simpa [hw] using h.symm
  have initial := S.first (by intro he; rw [he] at len; simp at len)
  have xSet : holeSet xs=(S.state 0).holes := by rw [S.start]; exact hx
  rcases history_with_initial (n:=P.length) sp hn S.state S.obstacle S.robot h0 h1 initial
    (fun k hk=>S.trans (k+1) (by omega)) xs nd xSet with ⟨H,hH0,hH,hcost,hfront⟩
  have active : ∀ task∈routeTasks T.cuts path n P, Active H task := by
    intro task htask
    rcases snapshots_cover_tasks sp hn parks S hw htask with ⟨hl,hc⟩
    exact ⟨hl,fun k hlo hhi=>(holeSet_true _ _).mp (by rw [hH k (by omega)]; exact hc k hlo hhi)⟩
  rcases build_task_chains H (dist_diag T.cuts) (dist_triangle T.cuts) S.obstacle hcost _
    (routeTasks_nodup sp parks) active (routeTasks_order T.cuts path n P) with ⟨C⟩
  refine ⟨S.obstacle,H,C,?_,hH0,?_⟩
  · have h := S.costBound
    rwa [len] at h
  · intro task htask hrear
    have hlocated := C.located task htask
    have htask' := (routeTasks_perm T.cuts path n P).mem_iff.mp htask
    rcases List.mem_map.mp htask' with ⟨x,hx,rfl⟩
    have hpos : 0<project T.cuts (path 0) (path n) x := by
      rcases List.mem_append.mp hx with hx|hx
      · rcases mainRange_mem.mp hx with ⟨i,hi,hin,rfl⟩
        rw [spine_project sp (by omega)]
        exact hi
      · rcases List.mem_map.mp hx with ⟨e,he,rfl⟩
        rw [parking_projection sp (parks.1 e he).2]
        exact (parks.1 e he).2.positive
    apply chain_initial_rear_delayed H (layers P) (taskWindow T.cuts (path 0) (path n) (layers P) x)
      _ hlocated.2 hlocated.1 rfl hpos hrear hfront
    intro r hr
    rcases List.mem_map.mp hr with ⟨e,he,rfl⟩
    exact (parks.1 e he).2.positive

#print axioms necessary_route_chains
end P2775Temporal
