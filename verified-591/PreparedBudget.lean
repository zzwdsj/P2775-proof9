import EligibleEntry
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}

def EligibleBudget (T : RootedTree) (w : World) (B : Nat) : Prop :=
  ∃ d q i P j, Eligible T w.robot d q.robot ∧ Primitive T.cutTree i d w q ∧
    ValidParks T.cutTree (ascent T q.robot) (T.dep q.robot) 0 P ∧
    ExactRoute T.cutTree (ascent T q.robot) (T.dep q.robot) P q.holes j ∧
    i + d.length + j + T.dep q.robot + 2*P.length ≤ B

theorem eligible_to_budget {w t o l} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true)
    (ne : w.robot ≠ T.root) (run : Primitive T.cutTree o l w t) (endAt : t.robot=T.root)
    (can : EligibleSplit T w.robot l) {B} (bound : o+l.length ≤ B) :
    EligibleBudget T w B := by
  obtain ⟨d,y,u,entry,up,rfl⟩ := can
  obtain ⟨q,i,j,eq,left,right⟩ := Trace.split run
  obtain ⟨last,ny⟩ := entry_end (short_is_entry entry.short ne) ne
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



inductive PreparedEntry (T : RootedTree) (s : Nat) (A : Holes) :
    List Nat → Nat → Holes → Nat → Prop where
  | direct : PreparedEntry T s A [] s A 0
  | child {a H p} : ForkAt T s a → Child T.par T.root s a →
      RearPrep T s A [a] a H p → PreparedEntry T s A [a] a H (cost T.cutTree.distance p)
  | probe {a H k p} : s≠T.root → T.par s≠T.root → (∀ b, ForkAt T s b) →
      Child T.par T.root s a → ProbePrep T s (T.par s) a A H k p →
      PreparedEntry T s A [T.par s,s,a] a H (k + cost T.cutTree.distance p)
  | deep {l u a H p} : Deep T s l u → ForkAt T u a → Child T.par T.root u a →
      RearPrep T s A (l++[u,a]) a H p →
      PreparedEntry T s A (l++[u,a]) a H (cost T.cutTree.distance p)

theorem PreparedEntry.sound {d H} (prep : PreparedEntry T s A d y H n)
    (va : ValidHoles T.cutTree A) (ha : A s=true) :
    Eligible T s d y ∧ Primitive T.cutTree n d ⟨s,A⟩ ⟨y,H⟩ := by
  cases prep with
  | direct => exact ⟨.direct,.nil _⟩
  | child f c h => exact ⟨.child f c,h.run va⟩
  | probe ne np f c h => exact ⟨.probe ne np f c,h.run va ha⟩
  | deep d f c h => exact ⟨.deep d f c,h.run va⟩


theorem prepare_entry {d} (ent : Eligible T s d y) (vs : T.valid s) (ne : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true)
    (run : Primitive T.cutTree n d ⟨s,A⟩ ⟨y,B⟩) :
    ∃ H i j, PreparedEntry T s A d y H i ∧ Primitive T.cutTree j [] ⟨y,H⟩ ⟨y,B⟩ ∧ i+j≤n := by
  cases ent with
  | direct => exact ⟨A,0,n,.direct,run,by omega⟩
  | child f c =>
    obtain ⟨H,p,k,h,post,b⟩ := rear_normalize (.last c) ne vs va ha run
    exact ⟨H,_,k,.child f c h,post,b⟩
  | @probe a ns np f c =>
    have vy := trace_valid_mem run vs y (by simp)
    obtain ⟨H,k,p,j,h,post,b⟩ :=
      probe_normalize va ha (child_not_parent T vs vy ne c).symm run
    exact ⟨H,_,j,.probe ns np f c h,post,b⟩
  | @deep l u a app f c =>
    have down : Descent T s (l++[u,y]) y := by
      simpa [List.append_assoc] using app.down (.last c)
    obtain ⟨H,p,k,h,post,b⟩ := rear_normalize down ne vs va ha run
    exact ⟨H,_,k,.deep app f c h,post,b⟩


def PreparedBudget (T : RootedTree) (w : World) (L : Nat) :=
  ∃ d y H i P j, PreparedEntry T w.robot w.holes d y H i ∧
    ValidParks T.cutTree (ascent T y) (T.dep y) 0 P ∧
    ExactRoute T.cutTree (ascent T y) (T.dep y) P H j ∧
    i + d.length + j + T.dep y + 2*P.length ≤ L

theorem prepare_budget {w : World} {L} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true)
    (ne : w.robot≠T.root) (h : EligibleBudget T w L) : PreparedBudget T w L := by
  obtain ⟨d,⟨y,F⟩,i,P,j,ent,run,parks,route,fee⟩ := h
  obtain ⟨H,k,r,prep,post,b⟩ := prepare_entry ent hr ne valid free run
  have left := (prep.sound valid free).2
  obtain ⟨vy,vh⟩ := primitive_valid_final left hr valid
  have fh := end_free left free
  have vf := (primitive_valid_final post vy vh).2
  have ff := end_free post fh
  have ny : y≠T.root := (entry_end (short_is_entry ent.short ne) ne).2
  have step := T.depth_step y vy ny
  have pos : 0<T.dep y := by omega
  obtain ⟨D,o,tail,bo⟩ := (rooted_route_iff (ascent_spine vy) pos parks vf ff j).mpr route
  refine ⟨d,y,H,k,P,r+j,prep,parks,?_,by dsimp at fee; omega⟩
  apply (rooted_route_iff (ascent_spine vy) pos parks vh fh (r+j)).mp
  exact ⟨D,r+o,post.append tail,by omega⟩

theorem prepared_budget_iff {w : World} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true) (L : Nat) :
    SolvesWithin T w L ↔ w.robot=T.root ∨ (w.robot≠T.root ∧ PreparedBudget T w L) := by
  constructor
  · intro sol
    by_cases ne : w.robot=T.root
    · exact .inl ne
    obtain ⟨t,o,l,goal,run,split,b⟩ := eligible_plan hr valid free ne sol
    exact .inr ⟨ne,prepare_budget hr valid free ne
      (eligible_to_budget hr valid free ne run goal split b)⟩
  · intro h
    apply (truncated_budget_iff hr valid free L).mpr
    rcases h with eq|⟨ne,d,y,H,i,P,j,prep,parks,route,fee⟩
    · exact .inl eq
    obtain ⟨ent,run⟩ := prep.sound valid free
    exact .inr ⟨ne,d,⟨y,H⟩,i,P,j,ent.short,run,parks,route,fee⟩

#print axioms prepare_entry
#print axioms prepare_budget
#print axioms prepared_budget_iff
end P2775Temporal
