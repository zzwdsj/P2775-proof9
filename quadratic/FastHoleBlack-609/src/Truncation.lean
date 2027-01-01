import DoublePark
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual
variable {T : RootedTree}
variable {u a z : Nat} {P : List ParkEntry} {E H : Holes} {b : PairList Nat} {G : List Event}

def Truncated (T : RootedTree) (s : Nat) (l : List Nat) :=
  Straight T.par T.root s l ∨
  (∃ a r, Child T.par T.root s a ∧ Continue T.par T.root a s r ∧ l=[a,s]++r) ∨
  ∃ p u y k r, Approach T s p u ∧ ForkAt T u y ∧ Child T.par T.root u y ∧
    Park T.par T.root u y k ∧ Continue T.par T.root u (T.par u) r ∧
    l=p++[u]++[y,u]++k++[T.par u]++r

theorem short_shape (va : T.valid a) (ca : Child T.par T.root u a)
    (fork : ForkAt T u a) {m} (cz : Child T.par T.root u z)
    (short : ShortStop T u z m) :
    ∃ y k, ForkAt T u y ∧ Child T.par T.root u y ∧ Park T.par T.root u y k ∧ m=[y,u]++k := by
  have all : ∀ y, ForkAt T u y := by
    intro y
    by_cases h : y=a
    · exact h.symm ▸ fork
    exact ⟨a,va,ca,Ne.symm h⟩
  rcases short with eq|⟨y,_,cy,diff,eq⟩
  · exact ⟨z,[],all z,cz,.none,eq⟩
  exact ⟨y,[z,u],all y,cy,.some z cz diff.symm,eq⟩


theorem realize_relaxed (S : SplitRoute T u P E a b G)
    (vu : T.valid u) (ne : u≠T.root) (ve : ValidHoles T.cutTree E)
    (ca : Child T.par T.root u a) (fork : ForkAt T u a)
    (vp : ValidParks T.cutTree (ascent T u) (T.dep u) 0 P)
    (ea : E a=true) (eu : E u=true) (ep : E (T.par u)=true) :
    ∃ t o y k, t.robot=T.root ∧ ForkAt T u y ∧ Child T.par T.root u y ∧
      Park T.par T.root u y k ∧
      Primitive T.cutTree o ([u]++[y,u]++k++(routeWords (ascent T u) (T.dep u) P).flatten)
        ⟨T.par u,E⟩ t ∧
      o+([y,u]++k).length ≤ cost T.cutTree.distance b +
        cost T.cutTree.distance (G.map Event.pair)+4 := by
  obtain ⟨D⟩ := prepare_relaxed S vu ne ve ca fork vp ea eu ep
  have vf := (primitive_valid_final D.run (T.parent_mem _ vu ne) ve).2
  have cert := resume_suffix S vu ne ve ca D.child vp vf D.freeU D.freeZ D.done
  have du := T.depth_step _ vu ne
  obtain ⟨F,j,post,fee⟩ :=
    (rooted_route_iff (ascent_spine vu) (by omega) vp vf D.freeU _).mpr cert
  obtain ⟨y,k,fy,cy,pk,eq⟩ := short_shape (ve a ea) ca fork D.child D.short
  refine ⟨⟨ascent T u (T.dep u),F⟩,D.k+j,y,k,ascent_root vu,fy,cy,pk,?_,?_⟩
  · rw [List.append_assoc [u] [y,u] k,← eq]
    exact D.run.append post
  · have price := cost_perm T.cutTree.distance (early_late u a b)
    rw [cost_append] at price
    rw [← eq]
    have := D.fee
    omega

#print axioms realize_relaxed


def ShortBudget (T : RootedTree) (w : World) (B : Nat) :=
  ∃ t o l, t.robot=T.root ∧ Primitive T.cutTree o l w t ∧
    Truncated T w.robot l ∧ o+l.length≤B

theorem Crossing.truncate {w o l} (W : Crossing T w o l)
    (hr : T.valid w.robot) (valid : ValidHoles T.cutTree w.holes) :
    ShortBudget T w (o+l.length) := by
  obtain ⟨q,L,S,fee⟩ := W.relax hr valid
  obtain ⟨ep,eu,ea⟩ := W.entrance
  have ve := (primitive_valid_final W.pre hr valid).2
  obtain ⟨t,d,y,k,goal,fork,cy,pk,run,bound⟩ :=
    realize_relaxed S W.vu (approach_end W.approach).2 ve W.ca W.fork W.parks ea eu ep
  rw [W.words] at run
  refine ⟨t,_,_,goal,W.pre.append run,.inr (.inr
    ⟨W.p,W.u,y,k,W.r,W.approach,fork,cy,pk,W.continuation,by simp [List.append_assoc]⟩),?_⟩
  have len := up_length (Nat.zero_le _) W.parks
  change (routeWords _ _ _).flatten.length=_ at len
  rw [W.words] at len
  have long := W.long
  have total := W.total
  simp only [List.length_append,List.length_cons,List.length_nil] at len bound ⊢
  omega

#print axioms Crossing.truncate

theorem first_fork_budget_iff {w : World} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true) (B : Nat) :
    SolvesWithin T w B ↔ ShortBudget T w B := by
  constructor
  · rintro ⟨t,o,l,goal,old,bound⟩
    obtain ⟨z,d,m,hz,run,opt,can⟩ :=
      canonical_optimum_exists T w hr valid free ⟨t,o,l,goal,old⟩
    have le := Nat.le_trans (opt t o l goal old).1 bound
    rcases locate_canonical hr valid free hz run opt can with h|h|h
    · exact ⟨z,d,m,hz,run,.inl h,le⟩
    · exact ⟨z,d,m,hz,run,.inr (.inl h),le⟩
    obtain ⟨p,u,y,e,k,r,app,fork,exc,pk,co,rfl⟩ := h
    by_cases eq : e=[y,u]
    · exact ⟨z,d,_,hz,run,.inr (.inr ⟨p,u,y,k,r,app,fork,excursion_first _ _ exc,
        pk,co,by rw [eq]⟩),le⟩
    obtain ⟨W⟩ := extract_crossing hr valid free hz app fork exc eq pk co run
    obtain ⟨t',i,l',endAt,plan,short,fee⟩ := W.truncate hr valid
    exact ⟨t',i,l',endAt,plan,short,Nat.le_trans fee le⟩
  · rintro ⟨t,o,l,h,run,_,le⟩
    exact ⟨t,o,l,h,run,le⟩

#print axioms first_fork_budget_iff

inductive ShortEntry (T : RootedTree) (s : Nat) : List Nat → Nat → Prop where
  | direct : ShortEntry T s [] s
  | child {a} : Child T.par T.root s a → ShortEntry T s [a] a
  | fork {p u a} : Approach T s p u → ForkAt T u a → Child T.par T.root u a →
      ShortEntry T s (p++[u,a]) a

theorem short_entry_split {s l} (h : Truncated T s l) :
    ∃ d y r, ShortEntry T s d y ∧ Straight T.par T.root y r ∧ l=d++r := by
  rcases h with up|⟨a,r,ca,co,eq⟩|⟨p,u,y,k,r,app,fork,cy,pk,co,eq⟩
  · exact ⟨[],s,l,.direct,up,rfl⟩
  · refine ⟨[a],a,s::r,.child ca,?_,eq⟩
    rw [← ca.2] at co ⊢
    exact .step a r ca.1 co
  · refine ⟨p++[u,y],y,u::(k++[T.par u]++r),.fork app fork cy,?_,
      by simp [eq,List.append_assoc]⟩
    have tail : Continue T.par T.root y u (k++[T.par u]++r) :=
      .step y u k r (approach_end app).2 pk co
    rw [← cy.2] at tail ⊢
    exact .step y _ cy.1 tail


theorem approach_entry {s p u} (app : Approach T s p u)
    {d y} (down : Descent T u d y) : Entry T s (p++[u]++d) y := by
  induction app generalizing d with
  | probe ne np _ => exact .probe ne np down
  | first ne c => exact .rear ne (.more c down)
  | next _ c _ ih => simpa [List.append_assoc] using ih (.more c down)


theorem short_is_entry {s d y} (h : ShortEntry T s d y) (ne : s≠T.root) :
    Entry T s d y := by
  cases h with
  | direct => exact .direct
  | child c => exact .rear ne (.last c)
  | fork app _ c => simpa [List.append_assoc] using approach_entry app (.last c)

def ShortEntryBudget (T : RootedTree) (w : World) (B : Nat) : Prop :=
  ∃ d q i P j, ShortEntry T w.robot d q.robot ∧ Primitive T.cutTree i d w q ∧
    ValidParks T.cutTree (ascent T q.robot) (T.dep q.robot) 0 P ∧
    ExactRoute T.cutTree (ascent T q.robot) (T.dep q.robot) P q.holes j ∧
    i + d.length + j + T.dep q.robot + 2*P.length ≤ B

theorem truncated_to_budget {w t o l} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true)
    (ne : w.robot ≠ T.root) (run : Primitive T.cutTree o l w t) (endAt : t.robot=T.root)
    (can : Truncated T w.robot l) {B} (bound : o+l.length ≤ B) :
    ShortEntryBudget T w B := by
  obtain ⟨d,y,u,entry,up,rfl⟩ := short_entry_split can
  obtain ⟨q,i,j,eq,left,right⟩ := Trace.split run
  obtain ⟨last,ny⟩ := entry_end (short_is_entry entry ne) ne
  have eqy : q.robot=y := Option.some.inj ((trace_last left).symm.trans last)
  subst y
  obtain ⟨hv,hq⟩ := primitive_valid_final left hr valid
  have fq := end_free left free
  obtain ⟨P,hP,words⟩ := straight_route right hv ny up
  have dep := T.depth_step q.robot hv ny
  refine ⟨d,q,i,P,j,entry,left,hP,?_,?_⟩
  · apply (rooted_route_iff (ascent_spine hv) (by omega) hP hq fq j).mp
    refine ⟨t.holes,j,?_,Nat.le_refl _⟩
    rw [words,ascent_root hv,← endAt]
    exact right
  · have len := up_length (Nat.zero_le _) hP
    change (routeWords _ _ _).flatten.length = _ at len
    rw [words] at len
    rw [List.length_append] at bound
    omega



theorem truncated_budget_iff {w : World} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true) (B : Nat) :
    SolvesWithin T w B ↔ w.robot=T.root ∨ (w.robot≠T.root ∧ ShortEntryBudget T w B) := by
  constructor
  · intro sol
    by_cases ne : w.robot=T.root
    · exact .inl ne
    obtain ⟨t,o,l,goal,run,h,le⟩ := (first_fork_budget_iff hr valid free B).mp sol
    exact .inr ⟨ne,truncated_to_budget hr valid free ne run goal h le⟩
  · intro short
    apply (global_budget_iff hr valid free B).mpr
    rcases short with eq|⟨ne,d,q,i,P,j,ent,left,parks,route,fee⟩
    · exact .inl eq
    exact .inr ⟨ne,d,q,i,P,j,short_is_entry ent ne,left,parks,route,fee⟩

#print axioms short_entry_split
#print axioms short_is_entry
#print axioms truncated_to_budget
#print axioms truncated_budget_iff
end P2775Temporal
