import RouteScript
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace

theorem task_vertex_valid {T path n P} (sp : Spine T path n) (parks : ValidParks T path n 0 P)
    {x} (h : x∈taskVertices path n P) : T.valid x := by
  rcases List.mem_append.mp h with h|h
  · rcases mainRange_mem.mp h with ⟨i,hi,hle,rfl⟩
    exact sp.valid i (by omega)
  · rcases List.mem_map.mp h with ⟨e,he,rfl⟩
    exact (parks.1 e he).2.edge.2.1

theorem task_vertex_positive {T path n P} (sp : Spine T path n) (parks : ValidParks T path n 0 P)
    {x} (h : x∈taskVertices path n P) :
    0<project T.cuts (path 0) (path n) x := by
  rcases List.mem_append.mp h with h|h
  · rcases mainRange_mem.mp h with ⟨i,hi,hle,rfl⟩
    rw [spine_project sp (by omega)]
    exact hi
  · rcases List.mem_map.mp h with ⟨e,he,rfl⟩
    rw [parking_projection sp (parks.1 e he).2]
    exact (parks.1 e he).2.positive

-- The exact earliest intervening park is the frame at epoch
-- lastEpoch(source)+1. Its side neighbour is the actual robot position.
theorem release_frame_safe {T path n P} (sp : Spine T path n) (hn : 0<n)
    (parks : ValidParks T path n 0 P) {e : Event}
    (epoch : e.epoch=lastEpoch (layers P) (project T.cuts (path 0) (path n) e.source)+1)
    (intervening : ∃ r∈layers P,
      project T.cuts (path 0) (path n) e.source<r ∧
      r<project T.cuts (path 0) (path n) e.target) :
    e.epoch<(routeWords path n P).length ∧
      let robot := ((path 0::((routeWords path n P).take e.epoch).flatten).getLast?).getD (path 0)
      e.source≠robot ∧ e.target≠robot ∧ T.avoid robot e.source e.target := by
  rcases earliest_park (layers P) (layers_ordered parks) intervening with
    ⟨pre,r,post,heq,hs,ht,hpre,hpost,hcount⟩
  rcases List.map_eq_append_iff.mp heq with ⟨A,B,hAB,hA,hB⟩
  rcases List.map_eq_cons_iff.mp hB with ⟨⟨u,z⟩,C,hC,hu,hpost'⟩
  change u=r at hu
  subst u
  have hP : P=A++(r,z)::C := by rw [hAB,hC]
  have hmem : (r,z)∈P := by rw [hP]; simp
  have hpark := (parks.1 (r,z) hmem).2
  have hlenA := congrArg List.length hA
  simp at hlenA
  have hepoch : e.epoch=A.length+1 := by rw [epoch,hcount,←hlenA]
  have hlenP : P.length=A.length+1+C.length := by rw [hP]; simp; omega
  have bound : e.epoch<(routeWords path n P).length := by rw [routeWords_len,hepoch,hlenP]; omega
  have start := frames_starts sp 0 none P hn (show 0≤n from Nat.zero_le _) parks e.epoch
    (by rw [frames_len,hepoch,hlenP]; omega)
  have hstart : Frame.start path ((frames n 0 none P).getD e.epoch default)=z := by
    rw [hP,hepoch]
    exact frame_after_park path n 0 none A C r z
  rw [hstart] at start
  change (path 0::((routeWords path n P).take e.epoch).flatten).getLast?=some z at start
  have hAvoid := straddling_park_avoids sp hpark hs ht
  refine ⟨bound,?_⟩
  rw [start]
  exact ⟨(endpoint_avoid hAvoid).1,(endpoint_avoid hAvoid).2,hAvoid⟩

theorem valid_pair_cost {T : CutTree} (color : Nat→Nat) (colorValid : ∀ x, color x=0↔T.valid x)
    (limit : Nat) (p : PairList Nat)
    (hs : ∀ x∈src p, T.valid x) (ht : ∀ x∈dst p, T.valid x) :
    cost (P2775Blocked.penalized T.distance color (limit+1)) p=cost T.distance p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨x,y⟩
    have hx := (colorValid x).2 (hs x (by simp [src]))
    have hy := (colorValid y).2 (ht y (by simp [dst]))
    have hh := ih (fun x hx=>hs x (List.mem_cons.mpr (.inr hx)))
      (fun x hx=>ht x (List.mem_cons.mpr (.inr hx)))
    simp [cost,P2775Blocked.penalized,hx,hy,hh]

-- A supply assignment in exactly the form used by proof9:
-- initial positive-layer pairs; each later task supplied by either a
-- still-unused rear hole or one expired earlier task, crossing a
-- strictly intermediate park. The supplied epoch is the earliest
-- such park, which can always be selected by earliest_park.
structure RouteAssignment (T : CutTree) (path : Nat→Nat) (n : Nat) (P : List ParkEntry)
    (a : Holes) (p : PairList Nat) (E : List Event) : Prop where
  srcDistinct : (src p).Nodup
  dstDistinct : (dst p).Nodup
  initialReady : ∀ x∈src p, a x=true
  initialFront : ∀ x∈src p, 0<project T.cuts (path 0) (path n) x
  initialTasks : ∀ x∈dst p, x∈taskVertices path n P
  releaseDistinct : DistinctSources E
  assigned : ∀ x∈taskVertices path n P, x∈dst p ∨ ∃ e∈E, e.target=x
  releaseSource : ∀ e∈E, (a e.source=true ∧ ¬0<project T.cuts (path 0) (path n) e.source) ∨
    e.source∈taskVertices path n P
  releaseTarget : ∀ e∈E, e.target∈taskVertices path n P
  releaseEpoch : ∀ e∈E, e.epoch=lastEpoch (layers P) (project T.cuts (path 0) (path n) e.source)+1
  intervening : ∀ e∈E, ∃ r∈layers P, project T.cuts (path 0) (path n) e.source<r ∧
    r<project T.cuts (path 0) (path n) e.target

-- SUFFICIENCY for the fully concrete framed ascent. The script is
-- generated automatically from a matching; costs, release safety,
-- target readiness, and genuine primitive realization are proved.
theorem sufficient_route_assignment {T path n P} (sp : Spine T path n) (hn : 0<n)
    (parks : ValidParks T path n 0 P) (conn : Connected T)
    (a : Holes) (valid : ValidHoles T a) (free : a (path 0)=true)
    (p : PairList Nat) (E : List Event) (A : RouteAssignment T path n P a p E) :
    ∃ b k, Primitive T k (routeWords path n P).flatten ⟨path 0,a⟩ ⟨path n,b⟩ ∧
      k≤cost T.distance p+cost T.distance (E.map Event.pair) := by
  classical
  let task := fun x=>x∈taskVertices path n P
  let rear := fun x=>a x=true ∧ ¬0<project T.cuts (path 0) (path n) x
  let D := spineLifetimes T.cuts (path 0) (path n) (layers P) task rear
  let eligible := fun x=>0<project T.cuts (path 0) (path n) x
  let limit := cost T.distance p+cost T.distance (E.map Event.pair)
  let color := fun x:Nat=>if T.valid x then 0 else 1
  have colorValid : ∀ x, color x=0↔T.valid x := by intro x; by_cases h:T.valid x <;> simp [color,h]
  let d := P2775Blocked.penalized T.distance color (limit+1)
  have segs : SimpleSegments T (path 0) (routeWords path n P) (path n) :=
    frames_simple sp 0 none P hn (show 0≤n from Nat.zero_le _) parks
  have safeE : ∀ e∈E, e.epoch<(routeWords path n P).length ∧
      let r := ((path 0::((routeWords path n P).take e.epoch).flatten).getLast?).getD (path 0)
      e.source≠r ∧ e.target≠r ∧ T.avoid r e.source e.target :=
    fun e he=>release_frame_safe sp hn parks (A.releaseEpoch e he) (A.intervening e he)
  rcases build_route_script (avoid:=T.avoid) segs 0 E
    (by intro e he; exact ⟨by omega,by simpa using (safeE e he).1⟩)
    (by intro e he i hi hEq; simp at hEq; rw [←hEq]; exact (safeE e he).2) with ⟨B⟩
  have emem : ∀ e, e∈events B.code ↔ e∈E := fun e=>B.matching.mem_iff
  have endRobot := scriptWalk_end B.walk
  have deadline : ∀ e∈events B.code, e.epoch≤D.first e.target := by
    intro e he
    exact (release_epoch_constraints T.cuts (path 0) (path n) (layers P) e
      (A.releaseEpoch e ((emem e).mp he)) (A.intervening e ((emem e).mp he))).2
  have hMoves : ∀ v k, .move v k∈B.code → D.task v ∧ D.first v≤k ∧ k≤D.last v := by
    intro v k hv
    rcases B.moveAt v k hv with ⟨i,hi,hki,hmem⟩
    have hi' : i<(frames n 0 none P).length := by simpa [routeWords] using hi
    unfold routeWords at hmem
    rw [getD_map_inrange _ _ default [] i hi'] at hmem
    simp at hki
    subst k
    exact frame_move_task sp hn parks hi' hmem
  have tElig : ∀ x∈dst p, eligible x := fun x hx=>task_vertex_positive sp parks (A.initialTasks x hx)
  have esafe : ∀ x y, eligible x → eligible y → x≠path 0 ∧ y≠path 0 ∧ T.avoid (path 0) x y := by
    intro x y hx hy
    have h := initial_positive_safe sp hn hx hy
    exact ⟨(endpoint_avoid h).1,(endpoint_avoid h).2,h⟩
  rcases realize_initial_then_releases (d:=d)
    (P2775Blocked.penalized_diag T.distance (dist_diag T.cuts) color (limit+1))
    (P2775Blocked.penalized_triangle T.distance (dist_triangle T.cuts) color (limit+1))
    (path 0) a p B.code D eligible free A.srcDistinct A.dstDistinct A.initialReady A.initialFront tElig esafe
    (fun x hx=>epoch_duration _ _)
    (fun x hx ht=>hx.2 (task_vertex_positive sp parks ht))
    (by intro x hx; exact ⟨hx.1,fun h=>hx.2 (A.initialFront x h)⟩)
    (by intro x hx; rcases A.assigned x hx with h|⟨e,he,ht⟩
        · exact .inl h
        · exact .inr ⟨e,(emem e).mpr he,ht,ht ▸ deadline e ((emem e).mpr he)⟩)
    (fun e he=>A.releaseSource e ((emem e).mp he))
    (by intro e he ht
        change lastEpoch (layers P) (project T.cuts (path 0) (path n) e.source)<e.epoch
        rw [A.releaseEpoch e ((emem e).mp he)]; omega)
    (fun e he=>A.releaseTarget e ((emem e).mp he))
    hMoves deadline B.ordered ((B.matching.map Event.source).nodup_iff.mpr A.releaseDistinct) (scriptWalk_geometry B.walk) with
    ⟨b,k,plan,hcost⟩
  have hInitCost : cost d p=cost T.distance p :=
    valid_pair_cost color colorValid limit p
      (fun x hx=>valid x (A.initialReady x hx)) (fun x hx=>task_vertex_valid sp parks (A.initialTasks x hx))
  have hEventCost : cost d (E.map Event.pair)=cost T.distance (E.map Event.pair) := by
    apply valid_pair_cost color colorValid limit
    · intro x hx
      simp only [src,List.map_map,Function.comp_def] at hx
      rcases List.mem_map.mp hx with ⟨e,he,rfl⟩
      rcases A.releaseSource e he with h|h
      · exact valid _ h.1
      · exact task_vertex_valid sp parks h
    · intro x hx
      simp only [dst,List.map_map,Function.comp_def] at hx
      rcases List.mem_map.mp hx with ⟨e,he,rfl⟩
      exact task_vertex_valid sp parks (A.releaseTarget e he)
  have hScriptCost : scriptCost d B.code=cost d (E.map Event.pair) := by
    rw [script_cost_events,cost_perm d (B.matching.map Event.pair)]
  rw [hInitCost,hScriptCost,hEventCost] at hcost
  have real := guarded_macro_real conn color colorValid limit plan valid hcost
  rw [B.trace,endRobot] at real
  exact ⟨b,k,real,hcost⟩

#print axioms sufficient_route_assignment
end P2775Temporal
