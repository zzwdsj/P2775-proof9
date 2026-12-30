import SameProbe
namespace P2775Concrete
open P2775Tree P2775Staged P2775Trace P2775Global P2775Grammar

theorem one_step_normalized {T : CutTree} {s y o h t}
    (old : Primitive T o [y] ⟨s,h⟩ t)
    (hs : T.valid s) (free : h s=true) :
    ∃ i j a, i+j=o ∧ t.robot=y ∧
      Primitive T i [] ⟨s,h⟩ ⟨s,a⟩ ∧
      Primitive T 0 [y] ⟨s,a⟩ ⟨y,a⟩ ∧
      Primitive T j [] ⟨y,a⟩ t ∧
      a s=true ∧ a y=true := by
  have hedge := (trace_first old).1
  have hne := CutTree.edge_ne hedge
  have nd : (s::[y]).Nodup := by simp [hne]
  rcases straight_primitive old hs free nd with ⟨i,j,a,hsum,hp,hm,hq,hfree⟩
  have hlast : t.robot=y := trace_last_concat (l:=[]) (z:=y) old
  rw [hlast] at hm hq
  exact ⟨i,j,a,hsum,hlast,hp,hm,hq,hfree _ (by simp),hfree _ (by simp)⟩

theorem guard_stationary {T : RootedTree} {limit q ban n a b}
    (h : P2775Blocked.StationarySlides T.cutTree.distance T.cutTree.edge q ban n a b) :
      P2775Blocked.StationarySlides (Guard T limit) T.cutTree.edge q ban n a b := by
  induction h with
  | nil hb => exact .nil hb
  | @slide a b x y n hedge hne hx hy h1 h2 hb hb' tail ih =>
    have he := guard_same (limit:=limit) hedge.1 hedge.2.1
    rw [←he]
    exact .slide hedge hne hx hy h1 h2 hb hb' ih

-- A round trip from a non-root vertex u to one neighbour y is useless
-- when u has at most one other neighbour. This applies both when the
-- parent of the turning point has degree two, and to an initial probe
-- from a start with only one rear child.
theorem no_degree_two_detour (T : RootedTree) {u y s o rest h t}
    (old : Primitive T.cutTree o ([y,u]++rest) ⟨u,h⟩ t)
    (opt : Opt T ⟨u,h⟩ o ([y,u]++rest)) (goal : t.robot=T.root)
    (hu : T.valid u) (hnv : u≠T.root)
    (valid : ValidHoles T.cutTree h) (free : h u=true)
    (edge : T.cutTree.edge u y)
    (noSide : ∀ x, ¬SideBan T u s y x) : False := by
  have old' : Primitive T.cutTree o ([y]++([u]++rest)) ⟨u,h⟩ t := old
  rcases old'.split with ⟨w1,i,r,hs,h1,hRest⟩
  rcases hRest.split with ⟨w2,j,k,hs2,h2,h3⟩
  rcases one_step_normalized h1 hu free with ⟨p,aCost,a,hpa,hy,hpre,hmove,hafter,hu0,hy0⟩
  have hvalid := primitive_valid_final h1 hu valid
  have hwfree := P2775BridgeTrace.end_free h1 free
  have w1eq : w1=⟨y,w1.holes⟩ := by cases w1; simp_all
  have h2' : Primitive T.cutTree j [u] ⟨y,w1.holes⟩ w2 := by rwa [←w1eq]
  rcases one_step_normalized h2' edge.2.1 (hy ▸ hwfree) with
    ⟨bCost,l,b,hbl,hu',hbefore,hreturn,hpost,hy1,hu1⟩
  rw [←w1eq] at hbefore
  have station : Primitive T.cutTree (aCost+bCost) [] ⟨y,a⟩ ⟨y,b⟩ := hafter.append hbefore
  have suffix : Primitive T.cutTree (l+k) rest ⟨u,b⟩ t := hpost.append h3
  have aValid := (primitive_valid_final hpre hu valid).2
  rcases holes_list T a aValid with ⟨A,nd,aset⟩
  rcases stationary_or_witness station (SideBan T u s y) with stat|⟨z,mid,i,j,hz,hole,_,_,_⟩
  · let limit := o+([y,u]++rest).length
    let d := Guard T limit
    let color := portColor T u s hu hnv
    have gs := guard_stationary (limit:=limit) stat
    have colored := P2775Blocked.blocked_slides_color (avoid:=T.cutTree.avoid)
      color y (SideBan T u s y) (fun x z he hx hz=>CutTree.edge_avoid he edge.2.1 hx hz)
      (fun x z he hn=>crossing_blocked_or_robot he hn) gs
    rcases P2775Blocked.replay_by_regions (d:=d) (adj:=T.cutTree.edge)
      (guard_diag T limit) (guard_triangle T limit) color y u a b (aCost+bCost)
      colored hu0 hu1 A nd aset (fun x z hx hz he=>same_port_avoid hx hz he) with ⟨c,hrep,hcost⟩
    have gpre := primitive_as_guarded (RootedTree.color T) (RootedTree.color_valid T) limit hpre hu
    have gpost := primitive_as_guarded (RootedTree.color T) (RootedTree.color_valid T) limit suffix hu
    have new : Trace d T.cutTree.avoid T.cutTree.edge (p+c+(l+k)) rest ⟨u,h⟩ t := by
      simpa using (gpre.append hrep).append gpost
    have optG := optimal_primitive_is_guarded (rooted_connected T) (RootedTree.color T) (RootedTree.color_valid T) valid opt
    have hh := optG t _ _ goal new
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  · exact noSide z hz

#print axioms no_degree_two_detour

-- Any such short detour anywhere in an optimal trace is excluded,
-- because the suffix of a lexicographic optimum remains optimal.
theorem no_degree_two_subtrace (T : RootedTree) {w t o pre rest u y s}
    (old : Primitive T.cutTree o (pre++[y,u]++rest) w t)
    (opt : Opt T w o (pre++[y,u]++rest)) (goal : t.robot=T.root)
    (hr : T.valid w.robot) (valid : ValidHoles T.cutTree w.holes)
    (free : w.holes w.robot=true)
    (lastU : (w.robot::pre).getLast?=some u)
    (hnv : u≠T.root) (edge : T.cutTree.edge u y)
    (noSide : ∀ x, ¬SideBan T u s y x) : False := by
  have h' : Primitive T.cutTree o (pre++([y,u]++rest)) w t := by simpa [List.append_assoc] using old
  rcases h'.split with ⟨q,i,j,hs,hpre,hpost⟩
  have hlast := trace_last hpre
  rw [lastU] at hlast
  have eq : q.robot=u := (Option.some.inj hlast).symm
  have opt' : Optimal T.cutTree.distance (fun _ x y=>T.cutTree.edge x y) T.cutTree.edge w t.robot
    (i+j) (pre++([y,u]++rest)) := by simpa [hs,List.append_assoc,goal,Opt] using opt
  have hopt := optimal_suffix hpre hpost opt'
  rcases primitive_valid_final hpre hr valid with ⟨hqvalid,hqholes⟩
  have hqfree := P2775BridgeTrace.end_free hpre free
  cases q with
  | mk r a =>
    change r=u at eq
    subst r
    exact no_degree_two_detour T hpost (by simpa [goal,Opt] using hopt) goal hqvalid hnv hqholes hqfree edge noSide

-- Select the turning edge of the descending excursion, and locate it
-- as a literal adjacent out-and-back pair in the primitive trace.
inductive Pivot (par : Nat→Nat) (target : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Prop where
  | leaf {u x} : Child par target u x → Pivot par target u x [x,u] u x
  | more {u x y l k p z} :
      Child par target u x → Pivot par target x y l p z →
      Park par target x y k → Pivot par target u x ([x]++l++k++[u]) p z

theorem pivot_exists {par : Nat→Nat} {target u x l}
    (h : Excursion par target u x l) : ∃ p z, Pivot par target u x l p z := by
  induction h with
  | leaf x hx => exact ⟨_,_,.leaf hx⟩
  | more x y l k hx he hp ih =>
    rcases ih with ⟨p,z,h⟩
    exact ⟨p,z,.more hx h hp⟩

theorem pivot_trace {par : Nat→Nat} {target u x l p z}
    (h : Pivot par target u x l p z) :
    Child par target p z ∧
      ∃ pre post, l=pre++[z,p]++post ∧ (u::pre).getLast?=some p := by
  induction h with
  | leaf hx => exact ⟨hx,[],[],rfl,by simp⟩
  | @more u x y l k p z hx he hk ih =>
    rcases ih with ⟨hchild,pre,post,htrace,hlast⟩
    refine ⟨hchild,[x]++pre,post++k++[u],?_,?_⟩
    · simp [htrace,List.append_assoc]
    · rw [List.getLast?_cons]
      change some ((x::pre).getLast?.getD u)=some p
      rw [hlast]; rfl

-- The parent of the turning point has a third neighbour. Therefore
-- it is genuinely a fork, not merely a degree-two corridor vertex.
theorem pivot_must_fork (T : RootedTree) {w t o pre e post x p z}
    (old : Primitive T.cutTree o (pre++e++post) w t)
    (opt : Opt T w o (pre++e++post)) (goal : t.robot=T.root)
    (hr : T.valid w.robot) (valid : ValidHoles T.cutTree w.holes)
    (free : w.holes w.robot=true)
    {u : Nat} (lastU : (w.robot::pre).getLast?=some u)
    (pivot : Pivot T.par T.root u x e p z)
    (hp : p≠T.root) :
    ∃ other, T.cutTree.edge p other ∧ other≠z ∧ other≠T.par p := by
  classical
  rcases pivot_trace pivot with ⟨hc,pref,suff,he,hlast⟩
  have shape : pre++e++post=(pre++pref)++[z,p]++(suff++post) := by
    simp [he,List.append_assoc]
  rw [shape] at old opt
  have epvalid : T.valid p := trace_valid_mem old hr p (by simp)
  have ezvalid : T.valid z := trace_valid_mem old hr z (by simp)
  have edge := child_edge T epvalid ezvalid hc
  by_cases found : ∃ other, T.cutTree.edge p other ∧ other≠z ∧ other≠T.par p
  · exact found
  · exfalso
    have lastP : (w.robot::(pre++pref)).getLast?=some p := by
      cases pref with
      | nil =>
        have eq : u=p := by simpa using hlast
        simpa [eq] using lastU
      | cons a pref =>
        change ((w.robot::pre)++(a::pref)).getLast?=some p
        rw [List.getLast?_append]
        have hl : (a::pref).getLast?=some p := by
          simpa [List.getLast?_cons] using hlast
        rw [hl]; rfl
    exact no_degree_two_subtrace T old opt goal hr valid free lastP hp edge
      (s:=T.par p) (fun other hb=>found ⟨other,hb.1,hb.2.2,hb.2.1⟩)

#print axioms no_degree_two_subtrace
#print axioms pivot_must_fork

theorem no_probe_one_rear_child (T : RootedTree) {s x o rest h t}
    (old : Primitive T.cutTree o ([T.par s,s]++rest) ⟨s,h⟩ t)
    (opt : Opt T ⟨s,h⟩ o ([T.par s,s]++rest)) (goal : t.robot=T.root)
    (hs : T.valid s) (hne : s≠T.root)
    (valid : ValidHoles T.cutTree h) (free : h s=true)
    (onlyRear : ∀ y, T.valid y → Child T.par T.root s y → y=x) :
    False := by
  have edge : T.cutTree.edge s (T.par s) :=
    CutTree.edge_symm (child_edge T (T.parent_mem s hs hne) hs ⟨hne,rfl⟩)
  apply no_degree_two_detour T (s:=x) old opt goal hs hne valid free edge
  intro y hb
  have he := cut_edge_to_rooted T hb.1
  rcases he.2.2 with h|h
  · exact hb.2.2 h.2.symm
  · exact hb.2.1 (onlyRear y he.2.1 h)

-- Natural-number minimization, independent of finiteness of the plan
-- representation. Minimize total cost and then robot count.
theorem minimum_nat (P : Nat→Prop) (existsP : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n≤m := by
  classical
  rcases existsP with ⟨n,hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m<n ∧ P m
    · rcases h with ⟨m,hm,hmP⟩
      exact ih m hm hmP
    · exact ⟨n,hn,fun m hm=>by
        by_cases he : m<n
        · exact False.elim (h ⟨m,he,hm⟩)
        · omega⟩

theorem optimal_primitive_exists (T : RootedTree) (w : World)
    (feasible : ∃ t o l, t.robot=T.root ∧ Primitive T.cutTree o l w t) :
    ∃ t o l, t.robot=T.root ∧ Primitive T.cutTree o l w t ∧ Opt T w o l := by
  let P := fun n : Nat => ∃ t o l, t.robot=T.root ∧ Primitive T.cutTree o l w t ∧ o+l.length=n
  rcases feasible with ⟨t,o,l,ht,hw⟩
  rcases minimum_nat P ⟨o+l.length,t,o,l,ht,hw,rfl⟩ with ⟨n,hn,hmin⟩
  let Q := fun j : Nat => ∃ t o l, t.robot=T.root ∧ Primitive T.cutTree o l w t ∧ o+l.length=n ∧ l.length=j
  rcases hn with ⟨t',o',l',ht',hw',hn'⟩
  rcases minimum_nat Q ⟨l'.length,t',o',l',ht',hw',hn',rfl⟩ with ⟨j,hj,hminj⟩
  rcases hj with ⟨t'',o'',l'',ht'',hw'',hn'',hj'⟩
  refine ⟨t'',o'',l'',ht'',hw'',?_⟩
  intro z p m hz hm
  have h := hmin (p+m.length) ⟨z,p,m,hz,hm,rfl⟩
  refine ⟨by omega,?_⟩
  intro he
  have q : Q m.length := ⟨z,p,m,hz,hm,by omega,rfl⟩
  have := hminj m.length q
  omega

theorem canonical_optimum_exists (T : RootedTree) (w : World)
    (hr : T.valid w.robot) (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true)
    (feasible : ∃ t o l, t.robot=T.root ∧ Primitive T.cutTree o l w t) :
    ∃ t o l, t.robot=T.root ∧ Primitive T.cutTree o l w t ∧ Opt T w o l ∧
      Canonical T.par T.root w.robot l := by
  rcases optimal_primitive_exists T w feasible with ⟨t,o,l,ht,hw,opt⟩
  exact ⟨t,o,l,ht,hw,opt,canonical_trajectory T hw hr valid free ht opt⟩

#print axioms no_probe_one_rear_child
#print axioms canonical_optimum_exists
end P2775Concrete
