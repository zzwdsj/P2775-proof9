import TaskChains
namespace P2775Temporal
open P2775Tree P2775Staged P2775Trace P2775Actual P2775Local P2775Concrete

theorem sumN_term_le {N : Nat} (f : Nat→Nat) {i} (hi : i<N) :
    f i≤sumN N f := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · subst i; simp [sumN]
    · have h := ih (by omega)
      simp [sumN]; omega

-- Labels can be chosen to preserve any region color that no actual
-- obstacle move crosses. Use a penalty larger than the whole movement
-- budget to force each matched pair to stay within its own color.
theorem labelled_color_transition
    {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}
    (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z≤d x y+d y z)
    (color : Nat→Nat) {o l s t}
    (old : Trace d (fun r x y => avoid r x y ∧ color x=color y) adj o l s t)
    (xs : List Nat) (nd : xs.Nodup) (hxs : holeSet xs=s.holes) :
    ∃ ys, ys.Nodup ∧ ys.length=xs.length ∧ holeSet ys=t.holes ∧ LabelCost d xs ys≤o ∧
      (∀ i, i<xs.length → (xs.getD i 0)∈ys → xs.getD i 0=ys.getD i 0) ∧
      (∀ i, i<xs.length → color (xs.getD i 0)=color (ys.getD i 0)) := by
  let d' := P2775Blocked.penalized d color (o+1)
  have old' : Trace d' avoid adj o l s t :=
    P2775Blocked.recost (by intro r x y h; simp [d',P2775Blocked.penalized,h.2])
      (by intro r x y h; exact h.1) old
  rcases labelled_transition (P2775Blocked.penalized_diag d diag color (o+1))
    (P2775Blocked.penalized_triangle d tri color (o+1))
    old'.counted xs nd hxs with ⟨ys,hnd,hlen,hy,hcost,hfixed⟩
  have hc' := label_cost_sum d' xs ys hlen.symm
  have hc := label_cost_sum d xs ys hlen.symm
  have cost_le : LabelCost d xs ys≤o := by
    rw [hc]
    apply Nat.le_trans (m:=LabelCost d' xs ys)
    · rw [hc']; apply sumN_mono
      intro i hi; unfold d' P2775Blocked.penalized; omega
    · exact hcost
  refine ⟨ys,hnd,hlen,hy,cost_le,hfixed,?_⟩
  intro i hi
  have hh := sumN_term_le (fun i=>d' (xs.getD i 0) (ys.getD i 0)) hi
  rw [←hc'] at hh
  by_cases he : color (xs.getD i 0)=color (ys.getD i 0)
  · exact he
  · change d (xs.getD i 0) (ys.getD i 0)+(if color (xs.getD i 0)=color (ys.getD i 0) then 0 else o+1)≤LabelCost d' xs ys at hh
    rw [if_neg he] at hh
    change LabelCost d' xs ys≤o at hcost
    omega

-- The initial stationary phase cannot move a rear hole into the front
-- of the turning point, even if a later arbitrary matching would have
-- permitted a fictitious exchange.
def frontColor (S : List Side) (s t x : Nat) : Nat :=
  if 0<project S s t x then 1 else 0

theorem initial_avoid_same_color {T path n}
    (sp : Spine T path n) (hn : 0<n) {x y}
    (h : T.avoid (path 0) x y) :
    frontColor T.cuts (path 0) (path n) x =
      frontColor T.cuts (path 0) (path n) y := by
  have edge := spine_edge sp (i:=0) (by omega)
  let P := Branch T.cuts (path 0) (path 1)
  have bX : 0<project T.cuts (path 0) (path n) x ↔ P x := by
    exact projection_branch sp (j:=1) (by omega) (by omega) x
  have bY : 0<project T.cuts (path 0) (path n) y ↔ P y := by
    exact projection_branch sp (j:=1) (by omega) (by omega) y
  unfold frontColor
  by_cases hx : 0<project T.cuts (path 0) (path n) x <;>
    by_cases hy : 0<project T.cuts (path 0) (path n) y
  · simp [hx,hy]
  · have hh := branch_distance T.compatible edge.2.2 (bX.mp hx) (fun h=>hy (bY.mpr h))
    change dist T.cuts x y<dist T.cuts x (path 0)+dist T.cuts (path 0) y at h
    rw [dist_symm T.cuts x (path 0)] at h
    omega
  · have hh := branch_distance T.compatible edge.2.2 (bY.mp hy) (fun h=>hx (bX.mpr h))
    change dist T.cuts x y<dist T.cuts x (path 0)+dist T.cuts (path 0) y at h
    rw [dist_symm T.cuts x (path 0)] at h
    rw [dist_symm T.cuts y x] at hh
    omega
  · simp [hx,hy]

-- Reclassify a stationary trace using a validity predicate on every
-- exchange at that fixed robot position.
theorem restrict_stationary_aux
    {d : Nat→Nat→Nat} {avoid avoid' : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}
    {o l s t} (h : Trace d avoid adj o l s t) :
    ∀ r a b, l=[] → s=⟨r,a⟩ → t=⟨r,b⟩ →
      (∀ x y, avoid r x y → avoid' r x y) →
      Trace d avoid' adj o [] ⟨r,a⟩ ⟨r,b⟩ := by
  induction h with
  | nil w =>
    intro r a b hl hs ht ha
    have eq := hs.symm.trans ht
    cases eq
    exact .nil _
  | @exchange r a e o l w h0 h1 h2 h3 h4 h5 tail ih =>
    intro r' a' b hl hs ht ha
    cases hs
    exact .exchange h0 h1 h2 h3 h4 (ha _ _ h5) (ih r _ b hl rfl ht ha)
  | robot h0 h1 h2 tail ih => intro r a b hl; simp at hl

theorem initial_labelled_transition {T path n o a b} (sp : Spine T path n) (hn : 0<n)
    (old : Primitive T o [] ⟨path 0,a⟩ ⟨path 0,b⟩) (hr : T.valid (path 0))
    (xs : List Nat) (nd : xs.Nodup) (hx : holeSet xs=a) :
    ∃ ys, ys.Nodup ∧ ys.length=xs.length ∧ holeSet ys=b ∧ LabelCost T.distance xs ys≤o ∧
      (∀ i, i<xs.length → (xs.getD i 0)∈ys → xs.getD i 0=ys.getD i 0) ∧
      (∀ i, i<xs.length → (0<project T.cuts (path 0) (path n) (ys.getD i 0) →
        0<project T.cuts (path 0) (path n) (xs.getD i 0))) := by
  let color := frontColor T.cuts (path 0) (path n)
  have colored : Trace T.distance (fun r x y=>T.avoid r x y ∧ color x=color y)
      T.edge o [] ⟨path 0,a⟩ ⟨path 0,b⟩ :=
    restrict_stationary_aux (primitive_as_macro old hr) _ _ _ rfl rfl rfl
      (fun x y h=>⟨h,initial_avoid_same_color sp hn h⟩)
  rcases labelled_color_transition (dist_diag T.cuts) (dist_triangle T.cuts) color colored xs nd hx with
    ⟨ys,hyn,hlen,hys,hcost,hstable,hcol⟩
  refine ⟨ys,hyn,hlen,hys,hcost,hstable,?_⟩
  intro i hi h
  have he := hcol i hi
  unfold color frontColor at he
  rw [if_pos h] at he
  by_cases hx : 0<project T.cuts (path 0) (path n) (xs.getD i 0)
  · exact hx
  · rw [if_neg hx] at he; omega

#print axioms initial_labelled_transition

-- Start from the concrete pre-preparation board, then choose a
-- color-preserving initial transition and align every later snapshot
-- with its predecessor. The initial origin of each label is retained.
theorem history_with_initial {T path D n} (sp : Spine T path D) (hn : 0<D)
    (states : Nat→World) (obstacle robot : Nat→Nat)
    (h0 : (states 0).robot=path 0) (h1 : (states 1).robot=path 0)
    (initial : Primitive T (obstacle 0) [] (states 0) (states 1))
    (steps : ∀ k, k<n → Counted T.distance T.avoid T.edge (obstacle (k+1)) (robot (k+1))
      (states (k+1)) (states (k+2)))
    (xs : List Nat) (nd : xs.Nodup) (hx : holeSet xs=(states 0).holes) :
    ∃ H : History T.distance (n+1) xs.length, H.pos 0=xs ∧
      (∀ k, k≤n+1 → holeSet (H.pos k)=(states k).holes) ∧
      (∀ k, k<n+1 → LabelCost T.distance (H.pos k) (H.pos (k+1))≤obstacle k) ∧
      (∀ i, i<xs.length → 0<project T.cuts (path 0) (path D) (H.at 1 i) →
        0<project T.cuts (path 0) (path D) (H.at 0 i)) := by
  have eta : ∀ w : World, w=⟨w.robot,w.holes⟩ := by intro w; cases w; rfl
  have eq0 : (states 0)=⟨path 0,(states 0).holes⟩ :=
    (eta (states 0)).trans (congrArg (fun r=> (⟨r,(states 0).holes⟩:World)) h0)
  have eq1 : (states 1)=⟨path 0,(states 1).holes⟩ :=
    (eta (states 1)).trans (congrArg (fun r=> (⟨r,(states 1).holes⟩:World)) h1)
  have initial' : Primitive T (obstacle 0) [] ⟨path 0,(states 0).holes⟩ ⟨path 0,(states 1).holes⟩ :=
    by rw [←eq0,←eq1]; exact initial
  rcases initial_labelled_transition sp hn initial' (sp.valid 0 (by omega)) xs nd hx with
    ⟨ys,hyn,hlen,hys,hycost,hystable,hyfront⟩
  rcases history_from_transports (dist_diag T.cuts) (dist_triangle T.cuts)
    (fun k=>states (k+1)) (fun k=>obstacle (k+1)) (fun k=>robot (k+1)) n
    (fun k hk=>steps k hk) ys hyn hys with ⟨H,hp0,hps,hpc⟩
  let pos : Nat→List Nat := fun k=>match k with | 0=>xs | j+1=>H.pos j
  have size : ∀ k, k≤n+1 → (pos k).length=xs.length := by
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      change (H.pos k).length=xs.length
      rw [H.size k (by omega),hlen]
  have nd' : ∀ k, k≤n+1 → (pos k).Nodup := by
    intro k hk
    cases k with
    | zero => exact nd
    | succ k => exact H.nodup k (by omega)
  have stable : ∀ k i, k<n+1 → i<xs.length → (pos k).getD i 0∈pos (k+1) →
      (pos k).getD i 0=(pos (k+1)).getD i 0 := by
    intro k i hk hi hmem
    cases k with
    | zero =>
      change xs.getD i 0∈H.pos 0 at hmem
      change xs.getD i 0=(H.pos 0).getD i 0
      rw [hp0] at hmem ⊢
      exact hystable i hi hmem
    | succ k =>
      exact H.stable k i (by omega) (by omega) hmem
  let H' : History T.distance (n+1) xs.length := ⟨pos,size,nd',stable⟩
  refine ⟨H',rfl,?_,?_,?_⟩
  · intro k hk
    cases k with
    | zero => exact hx
    | succ k => exact hps k (by omega)
  · intro k hk
    cases k with
    | zero =>
      change LabelCost T.distance xs (H.pos 0)≤obstacle 0
      rw [hp0]; exact hycost
    | succ k => exact hpc k (by omega)
  · intro i hi h
    change 0<project T.cuts (path 0) (path D) ((H.pos 0).getD i 0) at h
    rw [hp0] at h
    exact hyfront i hi h

-- Convert chronological separation in snapshot epochs into the
-- strict intervening-park condition on the original spine layers.
theorem strict_release_from_windows (P : List Nat) {i j : Nat}
    (h : lastEpoch P i<firstEpoch P j) :
    ∃ r∈P, i<r ∧ r<j := by
  have hij : i<j := by
    by_cases hn : i<j
    · exact hn
    · have hl : firstEpoch P j≤lastEpoch P i := by
        unfold firstEpoch lastEpoch
        clear h
        induction P with
        | nil => simp
        | cons r P ih =>
          simp only [List.filter_cons]
          by_cases h1 : r<j <;> by_cases h2 : r≤i <;> simp [h1,h2] <;> omega
      omega
  exact (strict_park_iff P hij).mp h

theorem chain_initial_rear_delayed {T : CutTree} {path : Nat→Nat} {D n N} (H : History T.distance n N)
    (P : List Nat) (task : TaskWindow) (tag : Nat)
    (loc : H.at task.first tag=task.vertex)
    (hi : tag<N)
    (first : task.first=firstEpoch P (project T.cuts (path 0) (path D) task.vertex)+1)
    (positive : 0<project T.cuts (path 0) (path D) task.vertex)
    (rear : ¬0<project T.cuts (path 0) (path D) (H.at 0 tag))
    (firstPreserved : ∀ i, i<N → 0<project T.cuts (path 0) (path D) (H.at 1 i) →
      0<project T.cuts (path 0) (path D) (H.at 0 i))
    (parkPositive : ∀ r∈P, 0<r) :
    ∃ r∈P, 0<r ∧ r<project T.cuts (path 0) (path D) task.vertex := by
  have hnonzero : 0<firstEpoch P (project T.cuts (path 0) (path D) task.vertex) := by
    by_cases h : 0<firstEpoch P (project T.cuts (path 0) (path D) task.vertex)
    · exact h
    · have eq : task.first=1 := by omega
      rw [eq] at loc
      exact False.elim (rear (firstPreserved tag hi (by rwa [loc])))
  unfold firstEpoch at hnonzero
  have existsPark : ∃ r∈P, r<project T.cuts (path 0) (path D) task.vertex := by
    let xs := P.filter (fun r=>r<project T.cuts (path 0) (path D) task.vertex)
    have h : 0<xs.length := hnonzero
    cases he : xs with
    | nil => rw [he] at h; simp at h
    | cons r rs =>
      have hmem : r∈xs := by simp [he]
      have hh := List.mem_filter.mp hmem
      exact ⟨r,hh.1,by simpa using hh.2⟩
  rcases existsPark with ⟨r,hr,hle⟩
  exact ⟨r,hr,parkPositive r hr,hle⟩

#print axioms history_with_initial
#print axioms strict_release_from_windows
#print axioms chain_initial_rear_delayed
end P2775Temporal
