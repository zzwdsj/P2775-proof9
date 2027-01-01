import Window
namespace Rows

theorem exact_reach (b : Block) (i : Nat) (u k : Int) :
    reach (row b i u false) k = (anchor b.f i (k+origin b) : Int) + u := by
  simp [reach,offset,limit,Bridge.v,req,row,anchor]
  omega

theorem virtual_reach (b : Block) (i t : Nat) (k : Int) :
    reach (row b i (32+t) true) k =
      (anchor b.f i (k+origin b) : Int) + 32 +
        (min t (count (win b i) (k+origin b)) : Nat) := by
  have eq : limit (row b i (32+t) true) = t := by simp [limit,Bridge.v,req,row];omega
  unfold reach offset
  rw [eq]
  simp only [row,anchor]
  omega

theorem exact_order (b : Block) {i j : Nat} {u v : Int} (le : i ≤ j) (uv : u ≤ v) :
    Dominates (row b i u false) (row b j v false) := by
  intro k
  rw [exact_reach,exact_reach]
  have := anchor_mono b.f le (k+origin b)
  omega

theorem within (b : Block) (i : Nat) {t u : Nat} (le : t ≤ u) :
    Dominates (row b i (32+t) true) (row b i (32+u) true) := by
  intro k
  rw [virtual_reach,virtual_reach]
  omega

theorem across (b : Block) {i j : Nat} (sep : i+6 ≤ j) (t u : Nat) :
    Dominates (row b i (32+t) true) (row b j (32+u) true) := by
  intro k
  rw [virtual_reach,virtual_reach]
  have z : i+width b i ≤ j := by unfold width;split <;> omega
  have m := anchor_mono b.f z (k+origin b)
  have a := anchor_window b.f i (width b i) (k+origin b)
  unfold win
  omega

structure Family (xs : List Row) : Prop where
  good : ∀ r ∈ xs, Good r
  order : xs.Pairwise Dominates

theorem spaced (start n step : Nat) :
    (List.range' start n step).Pairwise (fun i j => i+step ≤ j) := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro y m
    obtain ⟨i,_,e⟩ := List.mem_range'.mp m
    omega

-- AF.cpp 703-716. lo and hi are the two extreme input debts.
def terminal (b : Block) (hi : Int) : List Row :=
  let top := min (b.holes b.R) (hi-H b.f b.R)
  (List.range' 1 top.toNat).map fun (u : Nat) => row b b.R u false

def lowTest (b : Block) (lo hi u : Int) (i : Nat) : Bool :=
  let t := (H b.f i : Int)+u
  decide (t ≤ hi ∧ lo < t + (past b.f i).length + 1)

def low (b : Block) (lo hi u : Int) : List Row :=
  ((List.range' 1 (b.R-1)).filter (lowTest b lo hi u)).map fun i => row b i u false

variable {b : Block}
theorem terminal_ok (a : Local b) (hi : Int) : Family (terminal b hi) := by
  unfold terminal
  constructor
  · intro r m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,_,eq⟩ := List.mem_range'.mp hu
    exact row_ok a (by omega) (by omega) (by simp)
  · apply List.pairwise_map.mpr
    exact (spaced 1 _ 1).imp (fun h => exact_order b (by omega) (by omega))

theorem low_ok (a : Local b) (lo hi u : Int) (pos : 0 < u) : Family (low b lo hi u) := by
  unfold low
  constructor
  · intro r m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    obtain ⟨j,bnd,eq⟩ := List.mem_range'.mp (List.mem_filter.mp hi).1
    exact row_ok a (by omega) pos (by simp)
  · apply List.pairwise_map.mpr
    have pw := (spaced 1 (b.R-1) 1).sublist (List.filter_sublist (p := lowTest b lo hi u))
    exact pw.imp (fun h => exact_order b (by omega) (by omega))

-- AF.cpp 719-726, including a possibly empty v interval.
def firstV (b : Block) (lo : Int) (i : Nat) :=
  max 1 (lo-((H b.f i : Int)+32)-((past b.f i).length+1 : Nat)+1)
def lastV (b : Block) (hi : Int) (i : Nat) :=
  min ((win b i).length : Int) (hi-((H b.f i : Int)+32))
def chunk (b : Block) (lo hi : Int) (i : Nat) : List Row :=
  let f := firstV b lo i
  let l := lastV b hi i
  (List.range' f.toNat (l-f+1).toNat).map (fun (v : Nat) => row b i (32+v) true)
def colour (b : Block) (lo hi : Int) (c : Nat) : List Row :=
  (List.range' c ((b.R+5-c)/6) 6).flatMap (chunk b lo hi)

theorem chunk_mem {lo hi : Int} {r : Row} {i : Nat} :
    r ∈ chunk b lo hi i ↔ ∃ t : Nat, firstV b lo i ≤ t ∧ (t:Int) ≤ lastV b hi i ∧
        row b i (32+t) true = r := by
  unfold chunk
  simp only [List.mem_map,List.mem_range']
  have pos : 1 ≤ firstV b lo i := by unfold firstV;omega
  constructor
  · rintro ⟨t,⟨j,lt,eq⟩,h⟩
    exact ⟨t,by omega,by omega,h⟩
  · rintro ⟨t,f,l,h⟩
    exact ⟨t,⟨t-(firstV b lo i).toNat,by omega,by omega⟩,h⟩

theorem colour_ok (a : Local b) (lo hi : Int) (c : Nat) :
    Family (colour b lo hi c) := by
  unfold colour
  constructor
  · intro r m
    obtain ⟨i,im,rm⟩ := List.mem_flatMap.mp m
    obtain ⟨j,jb,eq⟩ := List.mem_range'.mp im
    obtain ⟨t,hf,hl,rfl⟩ := chunk_mem.mp rm
    unfold firstV at hf
    unfold lastV at hl
    exact row_ok a (by omega) (by omega) (by intro;omega)
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      unfold chunk
      apply List.pairwise_map.mpr
      exact (spaced _ _ 1).imp (fun h => within b i (by omega))
    · apply (spaced c _ 6).imp
      intro i j sep r mr s ms
      obtain ⟨t,_,_,rfl⟩ := chunk_mem.mp mr
      obtain ⟨u,_,_,rfl⟩ := chunk_mem.mp ms
      exact across b sep t u

#print axioms exact_reach
#print axioms virtual_reach
#print axioms exact_order
#print axioms within
#print axioms across
#print axioms spaced
#print axioms terminal_ok
#print axioms low_ok
#print axioms chunk_mem
#print axioms colour_ok
end Rows
