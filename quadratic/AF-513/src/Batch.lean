import Events
namespace Bridge
open Audit Round2

-- Only adjacent finite cells in an actual large request are required.
def Chain (b : Batch) : Prop :=
  ∀ i j, i+1 < b.n → j+1 < b.m →
    raw b (i+1) (j+1) - raw b (i+1) j ≤ raw b i (j+1) - raw b i j

structure Input (b : Batch) : Prop where
  cells : ∀ i j, i < b.n → j < b.m → Data (b.ask i) (b.f j)
  fixed : ∀ j, j < b.m → (b.f j).a + (b.f j).l = b.park.k
  large : 3 < b.m → 2 < b.n → Chain b

variable {b : Batch} {i j d : Nat}

theorem chain_monge (hn : 0 < b.n) (hm : 0 < b.m) (c : Chain b) :
    Monge (matrix b) := by
  have down : ∀ i r j, i ≤ r → r < b.n → j+1 < b.m →
      raw b r (j+1)-raw b r j ≤ raw b i (j+1)-raw b i j := by
    intro i r j ir rn jm
    induction r with
    | zero =>
      have : i=0 := by omega
      subst i; omega
    | succ r ih =>
      by_cases t : i=r+1
      · subst i; omega
      · exact Int.le_trans (c r j rn jm) (ih (by omega) (by omega))
  have rect : ∀ i r j k, i ≤ r → r < b.n → j ≤ k → k < b.m →
      raw b i j + raw b r k ≤ raw b i k + raw b r j := by
    intro i r j k ir rn jk km
    induction k with
    | zero =>
      have : j=0 := by omega
      subst j; omega
    | succ k ih =>
      by_cases t : j=k+1
      · subst j; omega
      · have := ih (by omega) (by omega)
        have := down i r k ir rn km
        omega
  intro i r j k ir jk
  unfold matrix view
  exact rect _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem selection (a : Input b) : Contract (matrix b) (priority b) b.n b.m (selected b) :=
  dispatch_ok _ (fun hm hn => chain_monge (by omega) (by omega) (a.large hm hn))

theorem cell (hi : i < b.n) (hj : j < b.m) :
    matrix b i j = value (b.ask i) (b.f j) := view_eq hi hj

def Feasible (b : Batch) (i : Nat) : Prop :=
  ∃ j, j < b.m ∧ ∃ t, t ≤ v (b.ask i) ∧ valid (b.ask i) (b.f j) t

-- Compete with every real allocation of every column, including j=0 shifts.
def RealBand (b : Batch) (i d j : Nat) : Prop :=
  (∃ t, t ≤ v (b.ask i) ∧ valid (b.ask i) (b.f j) t ∧
    ∀ k, k < b.m → ∀ z, z ≤ v (b.ask i) → valid (b.ask i) (b.f k) z →
      trial (b.ask i) (b.f j) t ≤ trial (b.ask i) (b.f k) z + d)

theorem near_valid (a : Input b) (hi : i < b.n) (hj : j < b.m) (hd : d < 4)
    (w : Near (matrix b) b.m i d j) :
    valid (b.ask i) (b.f j) (back (b.ask i) (b.f j)) ↔ Feasible b i := by
  constructor
  · exact fun h => ⟨j,hj,_,shift_bound _ _,h⟩
  · rintro ⟨k,hk,t,ht,ok⟩
    have z := w k hk
    rw [cell hi hj,cell hi hk] at z
    apply Classical.byContradiction
    intro bad
    have := gap (a.cells _ _ hi hk) (a.cells _ _ hi hj) ht ok bad
    omega

theorem real_band (a : Input b) (hi : i < b.n) (hj : j < b.m)
    (hd : d < 4) (ex : Feasible b i) :
    Near (matrix b) b.m i d j ↔ RealBand b i d j := by
  have px := projected (a.cells _ _ hi hj)
  constructor
  · intro w
    refine ⟨_,shift_bound _ _,(near_valid a hi hj hd w).mpr ex,?_⟩
    intro k hk z hz _
    have n := w k hk
    rw [cell hi hj,cell hi hk] at n
    have := ((projected (a.cells _ _ hi hk)).2 _ hz).1
    omega
  · rintro ⟨t,ht,ok,le⟩ k hk
    rw [cell hi hj,cell hi hk]
    have pk := projected (a.cells _ _ hi hk)
    have := (px.2 t ht).1
    by_cases y : valid (b.ask i) (b.f k) (back (b.ask i) (b.f k))
    · have := le k hk _ (shift_bound _ _) y
      omega
    · have := gap (a.cells _ _ hi hj) (a.cells _ _ hi hk) ht ok y
      omega

theorem callback_filter (a : Input b) (m : (i,j) ∈ (selected b).calls) :
    i < b.n ∧ j < b.m ∧
    (∃ d, d < 4 ∧ Top (matrix b) (priority b) b.n b.m i d j) ∧
    ((callback b (i,j)).status = .outside ↔ ¬Feasible b i) ∧
    ((callback b (i,j)).status = .enter ↔ Feasible b i ∧
      (b.ask i).u-back (b.ask i) (b.f j) ≤ (b.ask i).holes ∧ b.park.k ≤ (b.ask i).tasks) := by
  obtain ⟨hi,d,hd,w⟩ := (selection a).sound _ _ m
  have eq := near_valid a hi w.1 hd w.2.1
  obtain ⟨out,ent⟩ := check_iff b.park (b.ask i) (b.f j)
  unfold Fits at ent
  rw [eq] at out ent
  exact ⟨hi,w.1,⟨d,hd,w⟩,out,ent⟩

theorem four_cover (a : Input b) (hi : i < b.n) (hd : d < 4) (ex : Feasible b i) :
    ∃ j, (i,j) ∈ (selected b).calls ∧ j < b.m ∧ RealBand b i d j ∧
      valid (b.ask i) (b.f j) (back (b.ask i) (b.f j)) ∧
      ∀ k, k < b.m → RealBand b i d k → (b.f k).a ≤ (b.f j).a := by
  have hm : 0 < b.m := by obtain ⟨j,h,_⟩ := ex; omega
  obtain ⟨j,mem,w⟩ := (selection a).cover i d hi hd hm
  refine ⟨j,mem,w.1,(real_band a hi w.1 hd ex).mp w.2.1,
    (near_valid a hi w.1 hd w.2.1).mpr ex,?_⟩
  intro k hk bk
  exact (w.2.2 k hk ((real_band a hi hk hd ex).mpr bk)).1

theorem write_bounds (a : Input b) :
    (selected b).probes ≤ 37*b.n+25*b.m ∧ (frames b).length ≤ 4*b.n ∧
    (writes b).length ≤ 16*b.n ∧ ∀ q, (forRow b q).length ≤ 16 := by
  have h := selection a
  refine ⟨h.probes,by simpa [frames] using h.count,?_,?_⟩
  · rw [(frame_order b).2]
    have z := flat_bound (fun c => (callback b c).writes) (selected b).calls 4
      (fun c _ => (callback_spec b c).1)
    have := h.count
    omega
  · intro q
    rw [row_order]
    have z := flat_bound (fun c => (callback b c).writes) (atQ q (selected b).calls) 4
      (fun c _ => (callback_spec b c).1)
    have := h.perRow q
    omega

#print axioms chain_monge
#print axioms selection
#print axioms cell
#print axioms near_valid
#print axioms real_band
#print axioms callback_filter
#print axioms four_cover
#print axioms write_bounds
end Bridge
