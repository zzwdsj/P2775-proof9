import TaskLifetimes
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Trace

-- Parking vertices are adjacent to a strict spine interior, and
-- distinct from BOTH spine neighbours.
structure Parking (T : CutTree) (path : Nat→Nat) (n r z : Nat) : Prop where
  positive : 0<r
  interior : r<n
  edge : T.edge (path r) z
  offLeft : z≠path (r-1)
  offRight : z≠path (r+1)

theorem sep_valid {T : CutTree} {x y : Nat} (hx : T.valid x) (hy : T.valid y) (hne : x≠y) :
    0<dist T.cuts x y := by
  by_cases h : dist T.cuts x y=0
  · exact False.elim (hne (T.separating _ _ hx hy h))
  · omega

-- All points in the parked side branch project to exactly the park
-- layer, including those further below z. This is the precise
-- geometric reason a strictly straddling release cannot touch z.
theorem parking_branch_projection {T path n r z}
    (sp : Spine T path n) (park : Parking T path n r z)
    {x : Nat} (hx : Branch T.cuts (path r) z x) :
    project T.cuts (path 0) (path n) x=r := by
  have hr : r≤n := by have := park.interior; omega
  have hp := park.positive
  have left : T.edge (path r) (path (r-1)) := by
    have h := CutTree.edge_symm (spine_edge sp (i:=r-1) (by omega : r-1+1≤n))
    have he : r-1+1=r := by omega
    rwa [he] at h
  have right : T.edge (path r) (path (r+1)) := spine_edge sp (by have := park.interior; omega)
  have left0 : Branch T.cuts (path r) (path (r-1)) (path 0) := by
    unfold Branch
    rw [dist_symm T.cuts (path r) (path 0),sp.geodesic 0 r (by omega) hr]
    rw [dist_symm T.cuts (path (r-1)) (path 0),sp.geodesic 0 (r-1) (by omega) (by omega)]
    omega
  have rightN : Branch T.cuts (path r) (path (r+1)) (path n) := by
    unfold Branch
    rw [sp.geodesic r n hr (by omega),sp.geodesic (r+1) n (by have := park.interior; omega) (by omega)]
    have := park.interior
    omega
  have out0 := branch_disjoint T.compatible left.2.2 park.edge.2.2
    (sep_valid left.2.1 park.edge.2.1 (Ne.symm park.offLeft)) _ left0
  have outN := branch_disjoint T.compatible right.2.2 park.edge.2.2
    (sep_valid right.2.1 park.edge.2.1 (Ne.symm park.offRight)) _ rightN
  have d0 := branch_distance T.compatible park.edge.2.2 hx out0
  have dN := branch_distance T.compatible park.edge.2.2 hx outN
  rw [dist_symm T.cuts (path r) (path 0),sp.geodesic 0 r (by omega) hr] at d0
  rw [sp.geodesic r n hr (by omega)] at dN
  unfold project
  rw [dist_symm T.cuts (path 0) x,dist_symm T.cuts (path n) x,d0,dN,sp.geodesic 0 n (by omega) (by omega)]
  omega

theorem straddling_park_avoids {T path n r z}
    (sp : Spine T path n) (park : Parking T path n r z)
    {x y}
    (hx : project T.cuts (path 0) (path n) x<r)
    (hy : r<project T.cuts (path 0) (path n) y) :
    T.avoid z x y := by
  have h1 : ¬Branch T.cuts (path r) z x := fun h=>by
    have hh := parking_branch_projection sp park h
    omega
  have h2 : ¬Branch T.cuts (path r) z y := fun h=>by
    have hh := parking_branch_projection sp park h
    omega
  exact avoid_outside_branch T.compatible park.edge.2.2 (branch_self park.edge.2.2) h1 h2

theorem parking_projection {T path n r z} (sp : Spine T path n) (park : Parking T path n r z) :
    project T.cuts (path 0) (path n) z=r :=
  parking_branch_projection sp park (branch_self park.edge.2.2)

theorem same_branch_avoid_center {T : CutTree} {v z x y}
    (hx : Branch T.cuts v z x) (hy : Branch T.cuts v z y) :
    T.avoid v x y := by
  have ht := dist_triangle T.cuts x z y
  rw [dist_symm T.cuts x z] at ht
  unfold Branch at hx hy
  change dist T.cuts x y<dist T.cuts x v+dist T.cuts v y
  rw [dist_symm T.cuts x v]
  omega

-- Initial suppliers and all positive-layer tasks are on the same
-- branch from y, so the initial matching can legally be performed
-- while the robot is at the turning point y.
theorem initial_positive_safe {T path n}
    (sp : Spine T path n) (hn : 0<n) {x y}
    (hx : 0<project T.cuts (path 0) (path n) x)
    (hy : 0<project T.cuts (path 0) (path n) y) :
    T.avoid (path 0) x y := by
  have h1 := (projection_branch sp (j:=1) (by omega) (by omega) x).1 (by omega)
  have h2 := (projection_branch sp (j:=1) (by omega) (by omega) y).1 (by omega)
  exact same_branch_avoid_center h1 h2

-- Epoch counts for the set of parking layers. A task at a parking
-- center/side neighbour has duration two consecutive epochs, while
-- an ordinary center belongs to a single epoch.
def firstEpoch (parks : List Nat) (i : Nat) : Nat := (parks.filter (· < i)).length
def lastEpoch (parks : List Nat) (i : Nat) : Nat := (parks.filter (· ≤ i)).length

theorem epoch_duration (P : List Nat) (i : Nat) :
    firstEpoch P i≤lastEpoch P i := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons r P ih =>
    unfold firstEpoch lastEpoch at *
    simp only [List.filter_cons]
    by_cases h1 : r<i <;> by_cases h2 : r≤i <;> simp [h1,h2] <;> omega

-- Strictly separated by a park is EXACTLY the strict inequality
-- between the source's last epoch and the destination's first epoch.
-- No release in the very same park can provide its own stage's tasks.
theorem strict_park_iff (P : List Nat) {i j : Nat} (hij : i<j) :
    lastEpoch P i<firstEpoch P j ↔ ∃ r∈P, i<r ∧ r<j := by
  induction P with
  | nil => simp [firstEpoch,lastEpoch]
  | cons r P ih =>
    unfold firstEpoch lastEpoch at *
    simp only [List.filter_cons]
    have hle : (List.filter (fun x=>decide (x≤i)) P).length≤
        (List.filter (fun x=>decide (x<j)) P).length := by
      clear ih
      induction P with
      | nil => simp
      | cons a P ih =>
        simp only [List.filter_cons]
        by_cases h1 : a≤i <;> by_cases h2 : a<j <;> simp [h1,h2] <;> omega
    by_cases h1 : r≤i <;> by_cases h2 : r<j
    · simp [h1,h2,Nat.not_lt_of_ge h1,ih]
    · omega
    · have hi : i<r := by omega
      simp [h1,h2,hi]
      omega
    · have hn : ¬r<j := h2
      simp [h1,h2,hn,ih]

-- Earliest next parking epoch is lastEpoch(source)+1. The strict
-- intermediary-park rule implies this epoch meets the deadline of
-- the destination task.
theorem first_release_deadline (P : List Nat) {i j r : Nat}
    (hr : r∈P) (hi : i<r) (hj : r<j) :
    lastEpoch P i < lastEpoch P i+1 ∧ lastEpoch P i+1≤firstEpoch P j := by
  have h := (strict_park_iff P (by omega : i<j)).2 ⟨r,hr,hi,hj⟩
  omega

#print axioms straddling_park_avoids
#print axioms initial_positive_safe
#print axioms strict_park_iff

-- Construct the earliest valid release park, rather than assuming it
-- has been chosen. The prefix contains exactly the earlier parks.
theorem earliest_park (P : List Nat) {i j : Nat}
    (ordered : P.Pairwise (·<·))
    (existsPark : ∃ r∈P, i<r ∧ r<j) :
    ∃ pre r post, P=pre++r::post ∧ i<r ∧ r<j ∧
      (∀ x∈pre, x≤i) ∧ (∀ x∈post, r<x) ∧ lastEpoch P i=pre.length := by
  induction P with
  | nil => rcases existsPark with ⟨r,h,_,_⟩; contradiction
  | cons x P ih =>
    have hs := List.pairwise_cons.mp ordered
    by_cases hi : i<x
    · have hj : x<j := by
        rcases existsPark with ⟨r,hr,hir,hrj⟩
        rcases List.mem_cons.mp hr with rfl|hr
        · exact hrj
        · have hh := hs.1 r hr; omega
      refine ⟨[],x,P,rfl,hi,hj,by simp,hs.1,?_⟩
      unfold lastEpoch
      have hfilter : P.filter (·≤i)=[] := by
        have aux : ∀ L : List Nat, (∀ y∈L, i<y) → L.filter (·≤i)=[] := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons y L ih =>
            intro h
            have hh : ¬y≤i := by have := h y (by simp); omega
            simp [hh,ih (fun z hz=>h z (by simp [hz]))]
        exact aux _ (fun y hy=>by have := hs.1 y hy; omega)
      simp [Nat.not_le_of_lt hi,hfilter]
    · have htail : ∃ r∈P, i<r ∧ r<j := by
        rcases existsPark with ⟨r,hr,h1,h2⟩
        rcases List.mem_cons.mp hr with rfl|hr
        · contradiction
        · exact ⟨r,hr,h1,h2⟩
      rcases ih hs.2 htail with ⟨pre,r,post,hp,hr,hj,hpre,hpost,hcount⟩
      refine ⟨x::pre,r,post,by simp [hp],hr,hj,?_,hpost,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · omega
        · exact hpre y hy
      · unfold lastEpoch at *
        simp [Nat.le_of_not_gt hi,hcount]

#print axioms earliest_park
end P2775Temporal
