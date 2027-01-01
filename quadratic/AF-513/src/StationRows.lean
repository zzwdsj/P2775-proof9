import ChainRows
namespace Rows
open Bridge

-- Read the local slice of the depth prefix arrays and the white flags.
structure Slice where
  R : Nat
  N : Nat
  pos : Nat → Nat
  depth : Nat → Nat → Int
  J : Nat → Nat
  white : Nat → Bool
  holes : Nat → Int
  tasks : Nat → Int

def dep (s : Slice) (i j : Nat) := s.depth i (j+1) - s.depth i j
def sideOf (s : Slice) (i : Nat) :=
  (List.range' 0 (s.J i)).map (fun j => (s.pos i : Int) + dep s i j)
def centresOf (s : Slice) (i : Nat) :=
  ((List.range' (s.pos i) (s.pos (i+1)-s.pos i)).filter s.white).map (fun j : Nat => (j : Int))
def stations (s : Slice) : Units :=
  fun i => ⟨s.pos i,sideOf s i,centresOf s i⟩
def make (s : Slice) : Block := ⟨stations s,s.R,s.N,s.holes,s.tasks⟩
def sideCount (s : Slice) : Nat → Nat
  | 0 => 0
  | i+1 => sideCount s i + s.J i

structure SliceOK (s : Slice) : Prop where
  finish : s.R ≤ s.N
  positions : ∀ i, i ≤ s.N → s.pos i ≤ 1000
  increasing : ∀ i, i < s.N → s.pos i < s.pos (i+1)
  span : s.pos s.N - s.pos 0 + sideCount s s.N ≤ 1000
  bounds : ∀ i, i < s.N → ∀ j, j < s.J i → 0 ≤ dep s i j ∧ dep s i j ≤ 1000
  depths : ∀ i, i < s.N → ∀ j k, j ≤ k → k < s.J i → dep s i j ≤ dep s i k

variable {s : Slice}

theorem side_ordered (a : SliceOK s) {i : Nat} (hi : i < s.N) :
    Ordered (sideOf s i) (s.pos 0) := by
  refine ⟨?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro j k hj hk lt
    have jn : j < s.J i := by simpa using hj
    have kn : k < s.J i := by simpa using hk
    have le := a.depths i hi j k (by omega) kn
    simp
    omega
  · intro x hx
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,lt,eq⟩ := List.mem_range'.mp m
    have := a.bounds i hi j (by omega)
    have := a.positions i (by omega)
    have := a.positions 0 (by omega)
    omega

theorem centres_ordered (a : SliceOK s) {i : Nat} (hi : i < s.N) :
    Ordered (centresOf s i) (s.pos 0) := by
  refine ⟨?_,?_⟩
  · apply List.pairwise_map.mpr
    have z := (spaced (s.pos i) (s.pos (i+1)-s.pos i) 1).sublist
      (List.filter_sublist (p := s.white))
    exact z.imp (by intro j k jk;omega)
  · intro x hx
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,lt,eq⟩ := List.mem_range'.mp (List.mem_filter.mp m).1
    have := a.positions (i+1) hi
    have := a.positions 0 (by omega)
    omega

theorem slice_mass (a : SliceOK s) (n : Nat) (le : n ≤ s.N) :
    mass (stations s) n + s.pos 0 ≤ s.pos n + sideCount s n := by
  induction n with
  | zero => simp [mass,past,H,sideCount]
  | succ n ih =>
    have z := ih (by omega)
    have lt := a.increasing n le
    have y : (centresOf s n).length ≤ s.pos (n+1)-s.pos n := by
      unfold centresOf
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    have x : (sideOf s n).length = s.J n := by simp [sideOf]
    unfold mass at z ⊢
    rw [H,past,join_size,sideCount]
    change H (stations s) n + (centresOf s n).length +
      ((past (stations s) n).length + (sideOf s n).length) + s.pos 0 ≤ _
    omega

theorem local_of_slice (a : SliceOK s) : Local (make s) := by
  refine ⟨a.finish,?_,?_⟩
  · have := slice_mass a s.N (by omega)
    have := a.span
    change mass (stations s) s.N ≤ 1000
    omega
  · intro i hi
    exact ⟨side_ordered a hi,centres_ordered a hi⟩

theorem slice_arrays {base : Batch} {rs : List Row} (a : SliceOK s) (c : Columns base)
    (mem : rs ∈ calls (make s) base) :
    Arrays (assemble base rs) ∧ Chain (assemble base rs) :=
  segment_arrays (local_of_slice a) c mem

#print axioms side_ordered
#print axioms centres_ordered
#print axioms slice_mass
#print axioms local_of_slice
#print axioms slice_arrays
end Rows
