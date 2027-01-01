import TreeMetric

namespace P2775Tree
open P2775Trace

-- A finite tree is encoded by its edge cuts. Valid vertices have
-- distinct cut-membership vectors; invalid Nat indices are ignored.
structure CutTree where
  cuts : List Side
  compatible : CompatibleCuts cuts
  valid : Nat→Prop
  separating : ∀ x y, valid x → valid y → dist cuts x y=0 → x=y

def CutTree.edge (T : CutTree) (x y : Nat) : Prop :=
  T.valid x ∧ T.valid y ∧ dist T.cuts x y=1

def CutTree.avoid (T : CutTree) := Avoid T.cuts
def CutTree.distance (T : CutTree) := dist T.cuts

theorem CutTree.edge_symm {T : CutTree} {x y : Nat} (h : T.edge x y) :
    T.edge y x := ⟨h.2.1,h.1,(dist_symm T.cuts y x).trans h.2.2⟩

theorem CutTree.edge_ne {T : CutTree} {x y : Nat} (h : T.edge x y) : x≠y := by
  intro he; subst y; have hh := h.2.2; rw [dist_diag] at hh; omega

theorem CutTree.edge_avoid {T : CutTree} {r x y : Nat}
    (h : T.edge x y) (hr : T.valid r) (hx : x≠r) (hy : y≠r) :
    T.avoid r x y := by
  have h1 : 0<dist T.cuts x r := by
    by_cases hh : dist T.cuts x r=0
    · exact False.elim (hx (T.separating _ _ h.1 hr hh))
    · omega
  have h2 : 0<dist T.cuts r y := by
    by_cases hh : dist T.cuts r y=0
    · exact False.elim (hy (T.separating _ _ hr h.2.1 hh).symm)
    · omega
  change dist T.cuts x y < dist T.cuts x r+dist T.cuts r y
  have hd := h.2.2
  omega

-- An edge crossing the cut at a,b is necessarily that very edge.
theorem crossing_edge_unique {T : CutTree} {a b x y : Nat}
    (ab : T.edge a b) (xy : T.edge x y)
    (hx : Branch T.cuts a b x) (hy : ¬Branch T.cuts a b y) :
    x=b ∧ y=a := by
  have h := branch_distance T.compatible ab.2.2 hx hy
  have hxy := xy.2.2
  unfold Branch at hx
  have h1 : dist T.cuts b x=0 := by omega
  have h2 : dist T.cuts a y=0 := by omega
  exact ⟨(T.separating _ _ ab.2.1 xy.1 h1).symm,(T.separating _ _ ab.1 xy.2.1 h2).symm⟩

theorem walk_stays_branch {T : CutTree} {a b r l t}
    (ab : T.edge a b) (h : Walk T.edge r l t)
    (start : Branch T.cuts a b r) (avoidA : a∉r::l) :
    Branch T.cuts a b t := by
  induction h with
  | nil r => exact start
  | @cons r v l t edge tail ih =>
    have hv : Branch T.cuts a b v := by
      by_cases hh : Branch T.cuts a b v
      · exact hh
      · have eq := (crossing_edge_unique ab edge start hh).2
        exact False.elim (avoidA (by simp [eq]))
    exact ih hv (fun hx=>avoidA (List.mem_cons.mpr (.inr hx)))

-- Every simple walk in this cut representation is a shortest path.
-- The first edge's cut can never be crossed back without revisiting the
-- start. Induction then telescopes the metric by one per robot move.
theorem simple_is_geodesic {T : CutTree} {r l t}
    (h : Walk T.edge r l t) (nd : (r::l).Nodup) :
    dist T.cuts r t=l.length := by
  induction h with
  | nil r => simp [dist_diag]
  | @cons r v l t edge tail ih =>
    have hn := List.nodup_cons.mp nd
    have hr := branch_self edge.2.2
    have ht := walk_stays_branch edge tail hr hn.1
    unfold Branch at ht
    have eq := ih hn.2
    rw [ht,eq]
    simp

theorem Walk.valid_vertices {T : CutTree} {r l t} (h : Walk T.edge r l t)
    (hr : T.valid r) : ∀ x∈r::l, T.valid x := by
  induction h with
  | nil r => intro x hx; simpa using (List.mem_singleton.mp hx ▸ hr : T.valid x)
  | @cons r v l t edge tail ih =>
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · rwa [he]
    · exact ih edge.2.1 x he

-- Numeric projection of a vertex onto a fixed geodesic. No arbitrary
-- choice of attachment branch or nearest-point tie is involved.
def project (S : List Side) (s t x : Nat) : Nat :=
  (dist S s x+dist S s t-dist S t x)/2

theorem project_bound (S : List Side) (s t x : Nat) :
    project S s t x≤dist S s t := by
  have h := dist_triangle S s t x
  unfold project; omega

structure Spine (T : CutTree) (path : Nat→Nat) (len : Nat) : Prop where
  valid : ∀ i, i≤len → T.valid (path i)
  geodesic : ∀ i j, i≤j → j≤len → dist T.cuts (path i) (path j)=j-i

theorem spine_edge {T path len} (sp : Spine T path len) {i : Nat} (hi : i+1≤len) :
    T.edge (path i) (path (i+1)) :=
  ⟨sp.valid i (by omega),sp.valid (i+1) hi,by rw [sp.geodesic i (i+1) (by omega) hi]; omega⟩

theorem spine_project {T path len} (sp : Spine T path len) {i : Nat} (hi : i≤len) :
    project T.cuts (path 0) (path len) (path i)=i := by
  unfold project
  rw [sp.geodesic 0 i (by omega) hi,sp.geodesic 0 len (by omega) (by omega)]
  rw [dist_symm T.cuts (path len) (path i),sp.geodesic i len hi (by omega)]
  omega

theorem projection_branch {T path len} (sp : Spine T path len)
    {j : Nat} (hj : 0<j) (hle : j≤len) (x : Nat) :
    j≤project T.cuts (path 0) (path len) x ↔ Branch T.cuts (path (j-1)) (path j) x := by
  let a := path (j-1)
  let b := path j
  let s := path 0
  let t := path len
  have hab : T.edge a b := by
    have h := spine_edge sp (i:=j-1) (by omega)
    have eq : j-1+1=j := by omega
    rwa [eq] at h
  have sa : dist T.cuts s a=j-1 := by exact sp.geodesic 0 (j-1) (by omega) (by omega)
  have sb : dist T.cuts s b=j := by simpa [s,b] using sp.geodesic 0 j (by omega) hle
  have at' : dist T.cuts a t=len-(j-1) := sp.geodesic (j-1) len (by omega) (by omega)
  have bt : dist T.cuts b t=len-j := sp.geodesic j len hle (by omega)
  have st : dist T.cuts s t=len := by simpa [s,t] using sp.geodesic 0 len (by omega) (by omega)
  have hstart : ¬Branch T.cuts a b s := by
    unfold Branch
    rw [dist_symm T.cuts a s,dist_symm T.cuts b s,sa,sb]
    omega
  have htarget : Branch T.cuts a b t := by
    unfold Branch; rw [at',bt]; omega
  change j≤project T.cuts s t x ↔ Branch T.cuts a b x
  constructor
  · intro h
    by_cases hbranch : Branch T.cuts a b x
    · exact hbranch
    · have h1 := branch_distance T.compatible hab.2.2 htarget hbranch
      have h2 := dist_triangle T.cuts s a x
      have hta := dist_symm T.cuts t a
      rw [sa] at h2
      unfold project at h; rw [st] at h
      omega
  · intro h
    have h1 := branch_distance T.compatible hab.2.2 h hstart
    have h2 := dist_triangle T.cuts t b x
    rw [dist_symm T.cuts a s,sa,dist_symm T.cuts x s] at h1
    rw [dist_symm T.cuts t b,bt] at h2
    unfold Branch at h
    unfold project; rw [st]
    omega

-- Discharge the actual projection-cut premise of MonotoneReorder.
theorem projection_cut_of_spine {T path len} (sp : Spine T path len) :
    P2775Reorder.ProjectionCutProperty path
      (project T.cuts (path 0) (path len)) T.edge := by
  intro j x y edge side
  have hboundx := project_bound T.cuts (path 0) (path len) x
  have hboundy := project_bound T.cuts (path 0) (path len) y
  rw [sp.geodesic 0 len (by omega) (by omega)] at hboundx hboundy
  have hj : 0<j := by rcases side with h|h <;> omega
  have hle : j≤len := by rcases side with h|h <;> omega
  have ab := spine_edge sp (i:=j-1) (by omega : j-1+1≤len)
  have he : j-1+1=j := by omega
  rw [he] at ab
  rcases side with ⟨hx,hy⟩|⟨hy,hx⟩
  · have h1 := (projection_branch sp hj hle y).1 hy
    have h2 : ¬Branch T.cuts (path (j-1)) (path j) x :=
      fun h=>Nat.not_le_of_lt hx ((projection_branch sp hj hle x).2 h)
    exact .inr (crossing_edge_unique ab (CutTree.edge_symm edge) h1 h2).1
  · have h1 := (projection_branch sp hj hle x).1 hx
    have h2 : ¬Branch T.cuts (path (j-1)) (path j) y :=
      fun h=>Nat.not_le_of_lt hy ((projection_branch sp hj hle y).2 h)
    exact .inl (crossing_edge_unique ab edge h1 h2).1

#print axioms simple_is_geodesic
#print axioms projection_branch
#print axioms projection_cut_of_spine

theorem getD_mem {A : Type} (xs : List A) (i : Nat) (fallback : A) (hi : i<xs.length) :
    xs.getD i fallback∈xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ]
      exact List.mem_cons.mpr (.inr (ih i (by simp at hi; omega)))

theorem getD_independent {A : Type} (xs : List A) (i : Nat) (a b : A) (hi : i<xs.length) :
    xs.getD i a=xs.getD i b := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.getD_cons_succ]; exact ih i (by simp at hi; omega)

theorem all_in_branch {T : CutTree} {a b r l t}
    (ab : T.edge a b) (h : Walk T.edge r l t)
    (start : Branch T.cuts a b r) (avoidA : a∉r::l) :
    ∀ x∈r::l, Branch T.cuts a b x := by
  induction h with
  | nil r => intro x hx; simpa using (List.mem_singleton.mp hx ▸ start : Branch T.cuts a b x)
  | @cons r v l t edge tail ih =>
    have hv : Branch T.cuts a b v := by
      by_cases hh : Branch T.cuts a b v
      · exact hh
      · have eq := (crossing_edge_unique ab edge start hh).2
        exact False.elim (avoidA (by simp [eq]))
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · rwa [he]
    · exact ih hv (fun h=>avoidA (List.mem_cons.mpr (.inr h))) x he

-- All subsegments of a simple walk attain metric distance, proved
-- directly without assuming an input projection or shortest path.
theorem simple_walk_spine {T : CutTree} {r l t}
    (h : Walk T.edge r l t) (nd : (r::l).Nodup) (hr : T.valid r) :
    Spine T (fun i => (r::l).getD i t) l.length := by
  induction h with
  | nil r =>
    refine ⟨?_,?_⟩
    · intro i hi; have eq:i=0 := by simpa using hi
      subst i; simpa
    · intro i j hij hj
      have eq : j=0 := by simpa using hj
      subst j
      have eq : i=0 := by omega
      subst i; simp [dist_diag]
  | @cons r v l t edge tail ih =>
    have hn := List.nodup_cons.mp nd
    have sp := ih hn.2 edge.2.1
    refine ⟨?_,?_⟩
    · intro i hi
      exact Walk.valid_vertices (.cons edge tail) hr _
        (getD_mem _ _ _ (by simp; simp at hi; omega))
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => simp [dist_diag]
        | succ j =>
          have hj' : j≤l.length := by simp at hj; omega
          have h1 := sp.geodesic 0 j (by omega) hj'
          simp only [List.getD_cons_zero,Nat.sub_zero] at h1
          have h2 := all_in_branch edge tail (branch_self edge.2.2) hn.1
            ((v::l).getD j t) (getD_mem _ _ _ (by simp; omega))
          unfold Branch at h2
          simp only [List.getD_cons_zero,List.getD_cons_succ,Nat.sub_zero]
          omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          have hj' : j≤l.length := by simp at hj; omega
          have hij' : i≤j := by omega
          have h1 := sp.geodesic i j hij' hj'
          simp only [List.getD_cons_succ]
          omega

#print axioms simple_walk_spine
end P2775Tree
