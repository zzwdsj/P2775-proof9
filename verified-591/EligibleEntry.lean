import ProbePreparation
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n : Nat} {A B : Holes} {p : PairList Nat}

inductive Deep (T : RootedTree) (s : Nat) : List Nat → Nat → Prop where
  | first {u} : s≠T.root → Child T.par T.root s u → Deep T s [] u
  | next {p u a} : Deep T s p u → Child T.par T.root u a →
      ¬ForkAt T u a → Deep T s (p++[u]) a

theorem approach_cases {p u} (h : Approach T s p u) :
    Deep T s p u ∨ (p=[T.par s] ∧ u=s ∧ s≠T.root ∧ T.par s≠T.root ∧ ∀ a, ForkAt T s a) := by
  induction h with
  | probe ne np f => exact .inr ⟨rfl,rfl,ne,np,f⟩
  | first ne c => exact .inl (.first ne c)
  | next _ c nf ih =>
    rcases ih with d|⟨_,rfl,_,_,f⟩
    · exact .inl (.next d c nf)
    · exact False.elim (nf (f _))

theorem Deep.approach {p u} (h : Deep T s p u) : Approach T s p u := by
  induction h with
  | first ne c => exact .first ne c
  | next _ c f ih => exact .next ih c f

theorem Deep.down {p u d} (h : Deep T s p u) (tail : Descent T u d y) :
    Descent T s (p++[u]++d) y := by
  induction h generalizing d with
  | first _ c => exact .more c tail
  | next _ c _ ih => simpa [List.append_assoc] using ih (.more c tail)

inductive Eligible (T : RootedTree) (s : Nat) : List Nat → Nat → Prop where
  | direct : Eligible T s [] s
  | child {a} : ForkAt T s a → Child T.par T.root s a → Eligible T s [a] a
  | probe {a} : s≠T.root → T.par s≠T.root → (∀ b, ForkAt T s b) →
      Child T.par T.root s a → Eligible T s [T.par s,s,a] a
  | deep {p u a} : Deep T s p u → ForkAt T u a → Child T.par T.root u a →
      Eligible T s (p++[u,a]) a

theorem Eligible.short {d} (h : Eligible T s d y) : ShortEntry T s d y := by
  cases h with
  | direct => exact .direct
  | child _ c => exact .child c
  | probe ne np f c => exact .fork (.probe ne np f) (f _) c
  | deep h f c => exact .fork h.approach f c

theorem eligible_fork {p u} (h : Approach T s p u) (f : ForkAt T u y)
    (c : Child T.par T.root u y) : Eligible T s (p++[u,y]) y := by
  rcases approach_cases h with d|⟨rfl,rfl,ne,np,all⟩
  · exact .deep d f c
  · exact .probe ne np all c

def EligibleSplit (T : RootedTree) (s : Nat) (l : List Nat) :=
  ∃ d y r, Eligible T s d y ∧ Straight T.par T.root y r ∧ l=d++r

theorem fork_split {p u k r} (app : Approach T s p u)
    (fork : ForkAt T u y) (cy : Child T.par T.root u y)
    (pk : Park T.par T.root u y k) (co : Continue T.par T.root u (T.par u) r) :
    EligibleSplit T s (p++[u]++[y,u]++k++[T.par u]++r) := by
  refine ⟨p++[u,y],y,u::(k++[T.par u]++r),eligible_fork app fork cy,?_ ,
    by simp [List.append_assoc]⟩
  have tail : Continue T.par T.root y u (k++[T.par u]++r) :=
    .step y u k r (approach_end app).2 pk co
  rw [← cy.2] at tail ⊢
  exact .step y _ cy.1 tail

def EligiblePlan (T : RootedTree) (w : World) (B : Nat) :=
  ∃ t o l, t.robot=T.root ∧ Primitive T.cutTree o l w t ∧
    EligibleSplit T w.robot l ∧ o+l.length≤B

theorem Crossing.eligible {w o l} (W : Crossing T w o l)
    (hr : T.valid w.robot) (valid : ValidHoles T.cutTree w.holes) :
    EligiblePlan T w (o+l.length) := by
  obtain ⟨q,L,S,fee⟩ := W.relax hr valid
  obtain ⟨ep,eu,ea⟩ := W.entrance
  have ve := (primitive_valid_final W.pre hr valid).2
  obtain ⟨t,d,y,k,goal,fork,cy,pk,run,bound⟩ :=
    realize_relaxed S W.vu (approach_end W.approach).2 ve W.ca W.fork W.parks ea eu ep
  rw [W.words] at run
  refine ⟨t,_,_,goal,W.pre.append run,?_,?_⟩
  · simpa [List.append_assoc] using fork_split W.approach fork cy pk W.continuation
  have len := up_length (Nat.zero_le _) W.parks
  change (routeWords _ _ _).flatten.length=_ at len
  rw [W.words] at len
  have long := W.long
  have total := W.total
  simp only [List.length_append,List.length_cons,List.length_nil] at len bound ⊢
  omega

theorem eligible_plan {w : World} {B} (hr : T.valid w.robot)
    (valid : ValidHoles T.cutTree w.holes) (free : w.holes w.robot=true)
    (ne : w.robot≠T.root) (sol : SolvesWithin T w B) : EligiblePlan T w B := by
  obtain ⟨t,o,l,goal,old,bound⟩ := sol
  obtain ⟨z,d,m,hz,run,opt,can⟩ :=
    canonical_optimum_exists T w hr valid free ⟨t,o,l,goal,old⟩
  have le := Nat.le_trans (opt t o l goal old).1 bound
  rcases locate_canonical hr valid free hz run opt can with h|⟨a,r,ca,co,rfl⟩|h
  · exact ⟨z,d,m,hz,run,⟨[],_,m,.direct,h,rfl⟩,le⟩
  · obtain ⟨b,edge,diff,np⟩ := pivot_must_fork T (pre:=[]) (e:=[a,w.robot]) (post:=r)
      run opt hz hr valid free rfl (.leaf ca) ne
    have hb := cut_edge_to_rooted T edge
    have f : ForkAt T w.robot a :=
      ⟨b,hb.2.1,hb.2.2.resolve_left (fun h => np h.2.symm),diff⟩
    refine ⟨z,d,_,hz,run,⟨[a],a,w.robot::r,.child f ca,?_,rfl⟩,le⟩
    rw [← ca.2] at co ⊢
    exact .step a r ca.1 co
  obtain ⟨p,u,y,e,k,r,app,fork,exc,pk,co,rfl⟩ := h
  by_cases eq : e=[y,u]
  · subst e
    exact ⟨z,d,_,hz,run,fork_split app fork (excursion_first _ _ exc) pk co,le⟩
  obtain ⟨W⟩ := extract_crossing hr valid free hz app fork exc eq pk co run
  obtain ⟨t',i,l',endAt,plan,short,fee⟩ := W.eligible hr valid
  exact ⟨t',i,l',endAt,plan,short,Nat.le_trans fee le⟩

#print axioms eligible_plan
end P2775Temporal
