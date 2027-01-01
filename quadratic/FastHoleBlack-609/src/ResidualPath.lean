import ResidualCuts
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j : Nat} {A B : Holes} {p : PairList Nat}

structure Stem (T : RootedTree) (s : Nat) (l : List Nat) (u : Nat) : Prop where
  valid : ∀ z∈s::l, T.valid z
  simple : l.Nodup
  above : ∀ z∈l, z≠T.root ∧ z∈T.anc u
  same : ∀ v, v∉l → ∀ z∈s::l, T.safeSide v z=T.safeSide v u
  last : u∈s::l

theorem stem_nil (vs : T.valid s) : Stem T s [] s := by
  constructor <;> simp [vs]



theorem Stem.extend {l} (h : Stem T s l u) (vy : T.valid y)
    (cy : Child T.par T.root u y) : Stem T s (l++[y]) y := by
  have vu := h.valid u h.last
  have step := T.depth_step y vy cy.1
  rw [cy.2] at step
  have no : y∉l := by
    intro hy
    have := (ancestor_properties T vu y (h.above y hy).2).2.1
    omega
  constructor
  · intro z hz
    rw [← List.cons_append,List.mem_append] at hz
    rcases hz with g|g
    · exact h.valid z g
    · exact List.mem_singleton.mp g ▸ vy
  · exact List.pairwise_append.mpr ⟨h.simple,by simp,by
      intro z hz b hb e
      obtain rfl := List.mem_singleton.mp hb
      exact no (e ▸ hz)⟩
  · intro z hz
    rw [T.anc_step vy cy.1,cy.2]
    rcases List.mem_append.mp hz with g|g
    · exact ⟨(h.above z g).1,.tail _ (h.above z g).2⟩
    · obtain rfl := List.mem_singleton.mp g
      exact ⟨cy.1,.head _⟩
  · intro v hv z hz
    simp only [List.mem_append,List.mem_singleton,not_or] at hv
    rw [← List.cons_append,List.mem_append] at hz
    rcases hz with g|g
    · rw [h.same v hv.1 z g,safeSide_valid vu,safeSide_valid vy]
      simp [RootedTree.side,T.anc_step vy cy.1,cy.2,hv.2,Ne.symm hv.2]
    · rw [List.mem_singleton.mp g]
  · simp

theorem Deep.stem {l} (d : Deep T s l u) (v : ∀ z∈s::(l++[u]), T.valid z) :
    Stem T s (l++[u]) u := by
  induction d with
  | first _ c => exact (stem_nil (v s (by simp))).extend (v _ (by simp)) c
  | @next l u a d c _ ih =>
    apply Stem.extend _ (v a (by simp)) c
    apply ih
    intro z hz
    apply v
    simp at hz ⊢
    exact hz.imp_right (fun g => g.imp_right (fun f => Or.inl f))

#print axioms Deep.stem

theorem Stem.collapse {l} (h : Stem T s l u) (hz : j∈s::l) :
    residual T (l++[y]) i j = residual T (l++[y]) i u := by
  suffices aux : ∀ L : List Nat, (∀ z∈L, z∉l) →
      dist (L.map T.safeSide) i j = dist (L.map T.safeSide) i u by
    apply aux
    intro z hm g
    have := (List.mem_filter.mp hm).2
    simp [g] at this
  intro L
  induction L with
  | nil => intro; rfl
  | cons z L ih =>
    intro no
    simp only [List.map_cons,dist,sep,h.same z (no z (.head _)) j hz,
      ih (fun v hv => no v (.tail _ hv))]

#print axioms Stem.collapse

theorem dist_edges (T : RootedTree) (L : List Nat) (i j : Nat) :
    dist (L.map T.safeSide) i j = (L.map fun z => sep (T.safeSide z) i j).sum := by
  induction L with
  | nil => rfl
  | cons z L ih => simp [dist,ih]

theorem Stem.split {l} (h : Stem T s l u) (vy : T.valid y)
    (cy : Child T.par T.root u y) (vi : T.valid i) (vj : T.valid j)
    (ai : u∈T.anc i) (aj : u∈T.anc j) :
    T.cutTree.distance i j = sep (limb T u y) i j + residual T (l++[y]) i j := by
  have ext := h.extend vy cy
  have sub : l++[y] ⊆ T.vertices.filter (· != T.root) := by
    intro z hz
    exact List.mem_filter.mpr ⟨ext.valid _ (.tail _ hz),by simp [(ext.above z hz).1]⟩
  have perm := split_subset ext.simple (List.filter_sublist.nodup T.nd) sub
  have zero : (l.map fun z => sep (T.safeSide z) i j).sum=0 := by
    have eq : (l.map fun z => sep (T.safeSide z) i j) = l.map (fun _ => 0) := by
      apply List.map_congr_left
      intro z hz
      have m := (h.above z hz).2
      have a := safeSide_of_mem vi ((ancestor_properties T vi u ai).2.2.2.subset m)
      have b := safeSide_of_mem vj ((ancestor_properties T vj u aj).2.2.2.subset m)
      simp [sep,a,b]
    rw [eq]
    suffices ∀ t : List Nat, (t.map fun _ => 0).sum = (0:Nat) from this l
    intro t
    induction t <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add]
  have side : ∀ z, T.valid z → T.safeSide y z=limb T u y z := by
    intro z vz
    apply Bool.eq_iff_iff.mpr
    rw [safeSide_valid vz,RootedTree.side,List.contains_iff_mem,limb_true,← cy.2]
    exact (child_branch T vy cy.1 vz).symm
  change dist ((T.vertices.filter (· != T.root)).map T.safeSide) i j = _
  rw [dist_edges,weight_perm perm,List.map_append,sum_join,List.map_append,sum_join,zero,
    residual,dist_edges]
  simp [sep,side i vi,side j vj,otherEdges]

#print axioms Stem.split
end P2775Temporal

