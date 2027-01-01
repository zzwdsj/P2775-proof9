import JointBound
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}

-- false denotes a positive-layer initial hole, true a delayed release.
abbrev Supply := Bool × Nat
abbrev Wire := Supply × Nat
def spanFee (T : RootedTree) (e : Wire) := T.cutTree.distance e.1.2 e.2
def travel (T : RootedTree) (L : List Wire) := (L.map (spanFee T)).sum
def CanSend (T : RootedTree) (y : Nat) (P : List ParkEntry) (A : Holes)
    (b : Supply) (v : Nat) : Prop :=
  if b.1 then
    ((A b.2=true ∧ ¬0<level T y b.2) ∨ Tasks T y P b.2) ∧
    ∃ r∈layers P, level T y b.2<r ∧ r<level T y v
  else A b.2=true ∧ 0<level T y b.2

structure Routing (T : RootedTree) (y : Nat) (P : List ParkEntry) (A : Holes)
    (L : List Wire) : Prop where
  sources : (L.map Prod.fst).Nodup
  unique : (L.map Prod.snd).Nodup
  cover : ∀ v, v ∈ L.map Prod.snd ↔ Tasks T y P v
  send : ∀ e∈L, CanSend T y P A e.1 e.2

def wireInit (e : Nat × Nat) : Wire := ((false,e.1),e.2)
def wireRel (e : Event) : Wire := ((true,e.source),e.target)
def tagged (p : PairList Nat) (E : List Event) := p.map wireInit ++ E.map wireRel

theorem tagged_fee (T : RootedTree) (p : PairList Nat) (E : List Event) :
    travel T (tagged p E) = cost T.cutTree.distance p + cost T.cutTree.distance (E.map Event.pair) := by
  have hi : ((p.map wireInit).map (spanFee T)).sum = cost T.cutTree.distance p := by
    induction p with
    | nil => rfl
    | cons e p ih => exact congrArg (T.cutTree.distance e.1 e.2 + ·) ih
  have he : ((E.map wireRel).map (spanFee T)).sum = cost T.cutTree.distance (E.map Event.pair) := by
    induction E with
    | nil => rfl
    | cons e p ih => exact congrArg (T.cutTree.distance e.source e.target + ·) ih
  rw [travel,tagged,List.map_append,sum_join,hi,he]


variable {L M : List Wire}
theorem travel_perm (T : RootedTree) (hp : L.Perm M) : travel T L = travel T M := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ + ·) ih
  | swap => simp only [travel,List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem Routing.perm (a : Routing T y P A L) (hp : L.Perm M) : Routing T y P A M :=
  ⟨(hp.map Prod.fst).nodup_iff.mp a.sources,(hp.map Prod.snd).nodup_iff.mp a.unique,
   fun v => (hp.map Prod.snd).mem_iff.symm.trans (a.cover v),
   fun e he => a.send e (hp.mem_iff.mpr he)⟩

theorem tag_sources (p : PairList Nat) (E : List Event) :
    ((tagged p E).map Prod.fst).Nodup ↔ (src p).Nodup ∧ DistinctSources E := by
  rw [tagged,List.map_append,List.Nodup,List.pairwise_append]
  simp [List.pairwise_map,src,List.Nodup,DistinctSources,wireInit,wireRel]

theorem tag_targets (p : PairList Nat) (E : List Event) :
    (tagged p E).map Prod.snd = dst p ++ E.map Event.target := by
  simp [tagged,dst,List.map_map,Function.comp_def,wireInit,wireRel]

theorem untag (T : RootedTree) (y : Nat) (P : List ParkEntry) (L : List Wire) :
    ∃ p E, L.Perm (tagged p E) ∧
    ∀ e∈E, e.epoch=lastEpoch (layers P) (level T y e.source)+1 := by
  induction L with
  | nil => exact ⟨[],[],.nil,by simp⟩
  | cons e l ih =>
    obtain ⟨p,E,hp,he⟩ := ih
    obtain ⟨⟨b,x⟩,v⟩ := e
    cases b with
    | false => exact ⟨(x,v)::p,E,.cons _ hp,he⟩
    | true =>
      let e : Event := ⟨x,v,lastEpoch (layers P) (level T y x)+1⟩
      refine ⟨p,e::E,(List.Perm.cons _ hp).trans ?_,?_⟩
      · exact (List.perm_middle (a:=wireRel e) (l₁:=p.map wireInit) (l₂:=E.map wireRel)).symm
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|g
        · rfl
        · exact he a g

#print axioms tagged_fee
#print axioms untag

theorem exact_tagged :
    ExactRoute T.cutTree (ascent T y) (T.dep y) P A k ↔
      ∃ L, Routing T y P A L ∧ travel T L ≤ k := by
  constructor
  · rintro ⟨p,E,g,nd,le⟩
    refine ⟨tagged p E,⟨(tag_sources p E).mpr ⟨g.srcDistinct,g.releaseDistinct⟩,
      by rwa [tag_targets],?_,?_⟩,by rwa [tagged_fee]⟩
    · intro v
      rw [tag_targets,List.mem_append,List.mem_map]
      constructor
      · rintro (hv|⟨e,h,rfl⟩)
        · exact g.initialTasks v hv
        · exact g.releaseTarget e h
      · exact g.assigned v
    · intro e he
      rcases List.mem_append.mp he with h|h
      · obtain ⟨⟨x,v⟩,hh,rfl⟩ := List.mem_map.mp h
        have m : x∈src p := List.mem_map.mpr ⟨(x,v),hh,rfl⟩
        exact ⟨g.initialReady x m,g.initialFront x m⟩
      · obtain ⟨e,hh,rfl⟩ := List.mem_map.mp h
        exact ⟨g.releaseSource e hh,g.intervening e hh⟩
  · rintro ⟨L,g,le⟩
    obtain ⟨p,E,hp,epoch⟩ := untag T y P L
    have a := g.perm hp
    obtain ⟨nd,ne⟩ := (tag_sources p E).mp a.sources
    have uniq := a.unique
    have cov := a.cover
    rw [tag_targets] at uniq cov
    have init : ∀ x∈src p, A x=true ∧ 0<level T y x := by
      intro x hx
      obtain ⟨⟨x,v⟩,m,rfl⟩ := List.mem_map.mp hx
      exact a.send (wireInit (x,v)) (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    have rel : ∀ e∈E, ((A e.source=true ∧ ¬0<level T y e.source) ∨ Tasks T y P e.source) ∧
        ∃ r∈layers P, level T y e.source<r ∧ r<level T y e.target :=
      fun e m => a.send (wireRel e) (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    refine ⟨p,E,⟨nd,(List.pairwise_append.mp uniq).1,fun x hx => (init x hx).1,
      fun x hx => (init x hx).2,fun x hx => (cov x).mp (List.mem_append_left _ hx),ne,?_,
      fun e m => (rel e m).1,?_,epoch,fun e m => (rel e m).2⟩,uniq,?_⟩
    · intro x hx
      simpa only [List.mem_append,List.mem_map] using (cov x).mpr hx
    · exact fun e m => (cov _).mp (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    · rwa [← tagged_fee,← travel_perm T hp]

-- CHECKPOINT exact_tagged 双向编码 ExactRoute，按初始和释放分别去重，逆向重建最早执行时刻。
#print axioms exact_tagged

end P2775Temporal
