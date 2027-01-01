import Std

namespace P2775Reorder

-- Generic normalization with three action classes. No geometric or
-- numerical assumptions; only local adjacent commutation is required.
variable {S : Type}
abbrev Rel (S : Type) := S → S → Prop

inductive Run (A : Rel S) : Nat → S → S → Prop where
  | nil (s) : Run A 0 s s
  | cons {n s u t} : A s u → Run A n u t → Run A (n+1) s t

def Comm (A B : Rel S) : Prop :=
  ∀ {s u t}, A s u → B u t → ∃ v, B s v ∧ A v t

theorem commute_run {A B : Rel S} (h : Comm A B)
    {n s u t} (ha : A s u) (hb : Run B n u t) :
    ∃ v, Run B n s v ∧ A v t := by
  induction hb generalizing s with
  | nil u => exact ⟨s, Run.nil _, ha⟩
  | @cons n u w t hb1 hb2 ih =>
    rcases h ha hb1 with ⟨v,hb0,ha0⟩
    rcases ih ha0 with ⟨z,hb3,ha3⟩
    exact ⟨z, Run.cons hb0 hb3, ha3⟩

inductive Mixed (F M P : Rel S) : Nat → Nat → Nat → S → S → Prop where
  | nil (s) : Mixed F M P 0 0 0 s s
  | future {f m p s u t} : F s u → Mixed F M P f m p u t → Mixed F M P (f+1) m p s t
  | robot {f m p s u t} : M s u → Mixed F M P f m p u t → Mixed F M P f (m+1) p s t
  | past {f m p s u t} : P s u → Mixed F M P f m p u t → Mixed F M P f m (p+1) s t

theorem reorder {F M P : Rel S}
    (mf : Comm M F) (pf : Comm P F) (pm : Comm P M)
    {f m p s t} (h : Mixed F M P f m p s t) :
    ∃ u v, Run F f s u ∧ Run M m u v ∧ Run P p v t := by
  induction h with
  | nil s => exact ⟨s,s,Run.nil _,Run.nil _,Run.nil _⟩
  | future step tail ih =>
    rcases ih with ⟨u,v,hf,hm,hp⟩
    exact ⟨u,v,Run.cons step hf,hm,hp⟩
  | robot step tail ih =>
    rcases ih with ⟨u,v,hf,hm,hp⟩
    rcases commute_run mf step hf with ⟨z,hf',hm'⟩
    exact ⟨z,v,hf',Run.cons hm' hm,hp⟩
  | past step tail ih =>
    rcases ih with ⟨u,v,hf,hm,hp⟩
    rcases commute_run pf step hf with ⟨z,hf',hp'⟩
    rcases commute_run pm hp' hm with ⟨w,hm',hp''⟩
    exact ⟨z,w,hf',hm',Run.cons hp'' hp⟩

-- Concrete obstacle-motion semantics on a fixed monotone robot path.
structure Board where
  index : Nat
  occ : Nat → Bool

def slide (a : Nat → Bool) (u v : Nat) : Nat → Bool :=
  fun x => if x=u then false else if x=v then true else a x

theorem slide_other (a : Nat → Bool) {u v x : Nat}
    (hu : x ≠ u) (hv : x ≠ v) :
    slide a u v x = a x := by simp [slide,hu,hv]

theorem slide_comm (a : Nat → Bool) {u v x y : Nat}
    (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) :
    slide (slide a u v) x y = slide (slide a x y) u v := by
  funext z
  by_cases h1 : z=u <;> by_cases h2 : z=v <;> by_cases h3 : z=x <;> by_cases h4 : z=y <;>
    simp_all [slide]

variable (path proj : Nat → Nat) (edge : Nat → Nat → Prop)

def Future (a b : Board) : Prop :=
  ∃ u v, edge u v ∧ u ≠ v ∧
    a.index ≤ proj u ∧ a.index ≤ proj v ∧
    u ≠ path a.index ∧ v ≠ path a.index ∧
    a.occ u = true ∧ a.occ v = false ∧ b = ⟨a.index,slide a.occ u v⟩

def Past (a b : Board) : Prop :=
  ∃ u v, edge u v ∧ u ≠ v ∧
    proj u < a.index ∧ proj v < a.index ∧
    u ≠ path a.index ∧ v ≠ path a.index ∧
    a.occ u = true ∧ a.occ v = false ∧ b = ⟨a.index,slide a.occ u v⟩

-- The projection condition is explicit only for the two consecutive
-- main-path vertices, avoiding any hypothesis about indexes outside it.
def Robot (a b : Board) : Prop :=
  edge (path a.index) (path (a.index+1)) ∧
  proj (path a.index) = a.index ∧
  proj (path (a.index+1)) = a.index+1 ∧
  a.occ (path (a.index+1)) = false ∧
  b = ⟨a.index+1,a.occ⟩

theorem past_future_comm : Comm (Past path proj edge) (Future path proj edge) := by
  intro a b c hp hf
  rcases hp with ⟨u,v,he,huv,hup,hvp,hur,hvr,ho,hh,rfl⟩
  rcases hf with ⟨x,y,hff,hxy,hxp,hyp,hxr,hyr,hxo,hyf,rfl⟩
  simp only at hxp hyp hxr hyr hxo hyf
  have ux : u ≠ x := by intro h; rw [h] at hup; omega
  have uy : u ≠ y := by intro h; rw [h] at hup; omega
  have vx : v ≠ x := by intro h; rw [h] at hvp; omega
  have vy : v ≠ y := by intro h; rw [h] at hvp; omega
  have hx : a.occ x = true := by
    simpa [slide, Ne.symm ux, Ne.symm vx] using hxo
  have hy : a.occ y = false := by
    simpa [slide, Ne.symm uy, Ne.symm vy] using hyf
  refine ⟨⟨a.index,slide a.occ x y⟩, ?_, ?_⟩
  · exact ⟨x,y,hff,hxy,hxp,hyp,hxr,hyr,hx,hy,rfl⟩
  · refine ⟨u,v,he,huv,hup,hvp,hur,hvr,?_,?_,?_⟩
    · simpa [slide,ux,uy] using ho
    · simpa [slide,vx,vy] using hh
    · simp only [slide_comm a.occ ux uy vx vy]

theorem robot_future_comm : Comm (Robot path proj edge) (Future path proj edge) := by
  intro a b c hm hf
  rcases hm with ⟨he,hpr,hpn,hfree,rfl⟩
  rcases hf with ⟨u,v,huv,hne,hup,hvp,hur,hvr,ho,hh,rfl⟩
  change a.index+1 ≤ proj u at hup
  change a.index+1 ≤ proj v at hvp
  simp only at hur hvr ho hh
  have h0u : u ≠ path a.index := by intro h; rw [h,hpr] at hup; omega
  have h0v : v ≠ path a.index := by intro h; rw [h,hpr] at hvp; omega
  refine ⟨⟨a.index,slide a.occ u v⟩, ?_, ?_⟩
  · exact ⟨u,v,huv,hne,Nat.le_trans (Nat.le_succ _) hup,Nat.le_trans (Nat.le_succ _) hvp,h0u,h0v,ho,hh,rfl⟩
  · refine ⟨he,hpr,hpn,?_,rfl⟩
    simpa [slide, Ne.symm hur, Ne.symm hvr] using hfree

theorem past_robot_comm : Comm (Past path proj edge) (Robot path proj edge) := by
  intro a b c hp hm
  rcases hp with ⟨u,v,he,hne,hup,hvp,hur,hvr,ho,hh,rfl⟩
  rcases hm with ⟨hr,hpr,hpn,hfree,rfl⟩
  simp only at hpr hpn hfree hr
  have h1u : u ≠ path (a.index+1) := by intro h; rw [h,hpn] at hup; omega
  have h1v : v ≠ path (a.index+1) := by intro h; rw [h,hpn] at hvp; omega
  refine ⟨⟨a.index+1,a.occ⟩, ?_, ?_⟩
  · refine ⟨hr,hpr,hpn,?_,rfl⟩
    simpa [slide, Ne.symm h1u, Ne.symm h1v] using hfree
  · exact ⟨u,v,he,hne,Nat.lt_trans hup (Nat.lt_succ_self _),Nat.lt_trans hvp (Nat.lt_succ_self _),h1u,h1v,ho,hh,rfl⟩

-- A legal monotone trace, provided every obstacle move can be classified
-- ahead or behind, may be reordered into all future obstacle moves,
-- all robot moves, then all past obstacle moves, with identical counts
-- and endpoints. No shortest matching or trajectory normalization assumed.
theorem monotone_reorder {f m p : Nat} {s t : Board}
    (h : Mixed (Future path proj edge) (Robot path proj edge) (Past path proj edge)
      f m p s t) :
    ∃ u v, Run (Future path proj edge) f s u ∧
      Run (Robot path proj edge) m u v ∧
      Run (Past path proj edge) p v t :=
  reorder (robot_future_comm path proj edge) (past_future_comm path proj edge)
    (past_robot_comm path proj edge) h


-- Unclassified concrete obstacle slide.
def Obstacle (a b : Board) : Prop :=
  ∃ u v, edge u v ∧ u ≠ v ∧
    u ≠ path a.index ∧ v ≠ path a.index ∧
    a.occ u = true ∧ a.occ v = false ∧ b = ⟨a.index,slide a.occ u v⟩

-- Geometric hypothesis for tree projection: if an edge straddles the
-- boundary between projection indices <j and >=j, it touches path(j).
-- In a tree, cross-projection edges are exactly main-path edges.
def ProjectionCutProperty : Prop :=
  ∀ j u v, edge u v →
    ((proj u < j ∧ j ≤ proj v) ∨ (proj v < j ∧ j ≤ proj u)) →
    u = path j ∨ v = path j

theorem classify_obstacle (cut : ProjectionCutProperty path proj edge)
    {a b} (h : Obstacle path edge a b) :
    Future path proj edge a b ∨ Past path proj edge a b := by
  rcases h with ⟨u,v,he,huv,hur,hvr,ho,hf,hb⟩
  by_cases hu : proj u < a.index
  · by_cases hv : proj v < a.index
    · exact .inr ⟨u,v,he,huv,hu,hv,hur,hvr,ho,hf,hb⟩
    · exfalso
      rcases cut a.index u v he (.inl ⟨hu,by omega⟩) with h | h
      · exact hur h
      · exact hvr h
  · by_cases hv : proj v < a.index
    · exfalso
      rcases cut a.index u v he (.inr ⟨hv,by omega⟩) with h | h
      · exact hur h
      · exact hvr h
    · exact .inl ⟨u,v,he,huv,by omega,by omega,hur,hvr,ho,hf,hb⟩

inductive Legal (O M : Rel Board) : Nat → Nat → Board → Board → Prop where
  | nil (s) : Legal O M 0 0 s s
  | obstacle {o m s u t} : O s u → Legal O M o m u t → Legal O M (o+1) m s t
  | robot {o m s u t} : M s u → Legal O M o m u t → Legal O M o (m+1) s t

theorem classify_trace (cut : ProjectionCutProperty path proj edge)
    {o m s t} (h : Legal (Obstacle path edge) (Robot path proj edge) o m s t) :
    ∃ f p, f+p=o ∧
      Mixed (Future path proj edge) (Robot path proj edge) (Past path proj edge) f m p s t := by
  induction h with
  | nil s => exact ⟨0,0,rfl,Mixed.nil _⟩
  | obstacle step tail ih =>
    rcases ih with ⟨f,p,hs,hh⟩
    rcases classify_obstacle path proj edge cut step with hf|hp
    · exact ⟨f+1,p,by omega,Mixed.future hf hh⟩
    · exact ⟨f,p+1,by omega,Mixed.past hp hh⟩
  | robot step tail ih =>
    rcases ih with ⟨f,p,hs,hh⟩
    exact ⟨f,p,hs,Mixed.robot step hh⟩

theorem robot_block {m s t}
    (h : Run (Robot path proj edge) m s t) :
    t.index=s.index+m ∧ t.occ=s.occ ∧
      ∀ k, 0<k → k≤m → s.occ (path (s.index+k))=false := by
  induction h with
  | nil s =>
    refine ⟨by omega,rfl,?_⟩
    intro k hp hk
    omega
  | @cons n s u t step tail ih =>
    rcases step with ⟨he,hproj,hproj',hfree,rfl⟩
    rcases ih with ⟨hx,ho,hp⟩
    refine ⟨?_,ho,?_⟩
    · change t.index=s.index+1+n at hx
      omega
    · intro k hpos hk
      by_cases h : k=1
      · simpa [h] using hfree
      · have hpp := hp (k-1) (by omega) (by omega)
        change s.occ (path (s.index+1+(k-1)))=false at hpp
        have eq : s.index+1+(k-1)=s.index+k := by omega
        rwa [eq] at hpp

-- The straight-segment lemma, under the explicit tree projection cut
-- property. The obstacle movement count is preserved. The robot's
-- entire simple path is empty at the start of the robot-only block.
theorem straight_segment
    (cut : ProjectionCutProperty path proj edge)
    {o m s t} (h : Legal (Obstacle path edge) (Robot path proj edge) o m s t) :
    ∃ f p u v, f+p=o ∧
      Run (Future path proj edge) f s u ∧
      Run (Robot path proj edge) m u v ∧
      Run (Past path proj edge) p v t ∧
      (∀ k, 0<k → k≤m → u.occ (path (u.index+k))=false) := by
  rcases classify_trace path proj edge cut h with ⟨f,p,hs,hm⟩
  rcases monotone_reorder path proj edge hm with ⟨u,v,hf,hr,hp⟩
  exact ⟨f,p,u,v,hs,hf,hr,hp,(robot_block path proj edge hr).2.2⟩


-- A tree decomposed into its main path and branches attached at one
-- main-path vertex. Edges within any region have equal projections;
-- edges between regions are actual consecutive spine vertices.
def SpineEdges : Prop :=
  ∀ u v, edge u v →
    proj u = proj v ∨
      ∃ k,
        ((u = path k ∧ v = path (k+1) ∧ proj u = k ∧ proj v = k+1) ∨
         (v = path k ∧ u = path (k+1) ∧ proj v = k ∧ proj u = k+1))

theorem spine_projection_cut (h : SpineEdges path proj edge) :
    ProjectionCutProperty path proj edge := by
  intro j u v he hx
  rcases h u v he with hs | ⟨k,hs⟩
  · rcases hx with h | h <;> omega
  · rcases hs with ⟨hu,hv,hpu,hpv⟩ | ⟨hv,hu,hpv,hpu⟩
    · rcases hx with h | h
      · have hk : j=k+1 := by omega
        exact .inr (by rw [hk]; exact hv)
      · omega
    · rcases hx with h | h
      · omega
      · have hk : j=k+1 := by omega
        exact .inl (by rw [hk]; exact hu)

theorem straight_segment_of_spine (hsp : SpineEdges path proj edge)
    {o m s t} (h : Legal (Obstacle path edge) (Robot path proj edge) o m s t) :
    ∃ f p u v, f+p=o ∧
      Run (Future path proj edge) f s u ∧
      Run (Robot path proj edge) m u v ∧
      Run (Past path proj edge) p v t ∧
      (∀ k, 0<k → k≤m → u.occ (path (u.index+k))=false) :=
  straight_segment path proj edge (spine_projection_cut path proj edge hsp) h

#print axioms monotone_reorder
#print axioms straight_segment_of_spine
#print axioms straight_segment
end P2775Reorder
