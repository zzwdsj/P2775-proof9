import CostFinalResident
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

def forkSpace (n : Nat) := 3*(2+8*n+2*(n+1)) + 4*(n+1)+4*n+2*(n+1)
def gridSpace (a l : Nat) := 4*a+4*l+prefixLive a+prefixLive l+10
def cacheSpace (n r : Nat) := 3*(r+1)*(2*n+1)

-- One collect group, with both depth vectors, the order() scratch
-- and all DFS frames. Both bin sizes are charged up to all pushes.
theorem group_space (j : Job T W) (u : Nat) (v : T.valid u) (allow : Nat → Bool)
    (l r : List Tick) (e : groupTicks j.adj u allow=l++r) :
    let n := T.vertices.length
    let m := (starts l).length
    2+4*m+4*m+2*(m+1)≤2+8*n+2*(n+1) ∧ 10*active l≤10*(n+1) := by
  have h := fork_collect j u v allow l r e
  dsimp only
  omega
#print axioms group_space

theorem adjust_space (j : Job T W) (x : Ticket) (m : x∈tickets j) :
    let n := T.vertices.length
    let i := x.2.m-1
    let g := x.2.g
    4*(i+1)+4*g+(i+1)+(g+1)≤4*(n+1)+4*n+2*(n+1) := by
  obtain ⟨z,mz,h⟩ := ticket_adjust j m
  obtain ⟨a,b,_⟩ := vector_cap j mz
  dsimp only [AdjustedOK] at h
  dsimp only [Vectors.sizeY,Vectors.sizeG] at a b
  dsimp only
  omega
#print axioms adjust_space

-- Source observations, including a request on a cache-disabled corridor.
-- No assumptions on vector capacity or sums of live cells.
inductive LocalSpace (j : Job T W) : Nat → Prop where
  | quiet : LocalSpace j 0
  | fork : LocalSpace j (forkSpace T.vertices.length)
  | pay (x : Ticket) (m : x∈tickets j) (r z : Pay) :
      LocalSpace j (forkSpace T.vertices.length + gridSpace
        (cppRow (nativeBins j x) (x.2.h-1) r z true).length
        (cppRow (nativeBins j x) (x.2.h-1) r z false).length)
  | station (r : Layer) (m : r∈rows T W.robot W.holes) : LocalSpace j (prefixLive r.side.length)
  | chain (l c d : List Layer) (eq : rows T W.robot W.holes=l++c++d) (on : Bool) :
      LocalSpace j (if on then cacheSpace T.vertices.length c.length else 0)

theorem station_length (j : Job T W) (r : Layer) (m : r∈rows T W.robot W.holes) :
    r.side.length≤T.vertices.length := by
  have a : mass (rows T W.robot W.holes)<T.vertices.length := (capacity_totals j.vs j.va).2.2
  have aux (l : List Layer) (h : r∈l) : r.side.length≤mass l := by
    induction l with
    | nil => contradiction
    | cons x xs ih =>
      rw [show mass (x::xs)=1+x.side.length+mass xs by simp [mass,units]]
      rcases List.mem_cons.mp h with rfl|b
      · omega
      have := ih b
      omega
  exact Nat.le_trans (aux _ m) (Nat.le_of_lt a)
#print axioms station_length

theorem workspace_bound (j : Job T W) {w : Nat} (phase : LocalSpace j w) :
    resident j+w≤peakCells T.vertices.length := by
  let n := T.vertices.length
  have two : 2≤n := distinct_length (l:=[W.robot,T.root])
    (by simp [j.ns]) (by simp [show W.robot∈T.vertices from j.vs,T.root_mem])
  have sq := Nat.mul_le_mul_left n two
  have room : w≤18*(n*n)+130*n+110 := by
    cases phase with
    | quiet => omega
    | fork => unfold forkSpace n; omega
    | pay x m r z =>
      rw [bins_eq j m]
      have a := (row_small j m r z true).1
      have b := (row_small j m r z false).1
      unfold gridSpace prefixLive forkSpace n
      omega
    | station r m =>
      have := station_length j r m
      unfold prefixLive n
      omega
    | chain l c d eq on =>
      have k := Nat.lt_of_le_of_lt (suffix_size _) (capacity_totals j.vs j.va).1
      rw [eq,List.length_append,List.length_append] at k
      have a := Nat.mul_le_mul (show 3*(c.length+1)≤3*n by unfold n; omega)
        (show 2*n+1≤3*n by omega)
      rw [Nat.mul_mul_mul_comm] at a
      unfold cacheSpace
      unfold n at *
      split <;> omega
  have := resident_bound j
  unfold peakCells
  unfold n at *
  omega
#print axioms workspace_bound

-- Prefix indices denote previous/new allocations for a single push.
-- The model even allows both vectors to hold two allocations at once.
def doubleSpace (c : Caps) (b : Batch) (i i' k k' : Nat) :=
  let r := fun x => ((Vec.mk 0 c.1 0).batch x).cap
  let u := fun x => ((Vec.mk 0 (max c.2 b.1) 0).batch x).cap
  22*(r i+r i') + 5*(max c.2 (u k)+u k')

inductive Storage (j : Job T W) : Nat → Prop where
  | boundary (l r : List Batch) (eq : batches j=l++r) :
      Storage j (22*(travel (0,0) l).1.1+5*(travel (0,0) l).1.2)
  | during (l r : List Batch) (b : Batch) (eq : batches j=l++b::r)
      (i i' k k' : Nat) (a : i≤b.1) (a' : i'≤b.1) (d : k≤b.2) (d' : k'≤b.2) :
      Storage j (doubleSpace (travel (0,0) l).1 b i i' k k')

theorem storage_bound (j : Job T W) {s : Nat} (atTime : Storage j s) :
    s≤1072*(T.vertices.length*T.vertices.length) := by
  cases atTime with
  | boundary l r eq =>
    have h := (execution_cost j).2.2.1 l r eq
    unfold Within at h
    omega
  | during l r b eq i i' k k' a a' d d' =>
    let c := (travel (0,0) l).1
    have h : Within T.vertices.length c := (execution_cost j).2.2.1 l (b::r) eq
    have v := (batches_ok j).2 b (by rw [eq]; simp)
    have x := grow ⟨0,c.1,0⟩ i (Nat.zero_le _)
    have y := grow ⟨0,c.1,0⟩ i' (Nat.zero_le _)
    have z := grow ⟨0,max c.2 b.1,0⟩ k (Nat.zero_le _)
    have t := grow ⟨0,max c.2 b.1,0⟩ k' (Nat.zero_le _)
    simp only [Within,ValidBatch,doubleSpace,c,peakCells] at *
    omega
#print axioms storage_bound

theorem live_peak (j : Job T W) {w s : Nat} (phase : LocalSpace j w) (dp : Storage j s) :
    let n := T.vertices.length
    resident j+w+s≤5*peakCells n ∧ resident j+w+s≤1572*(n*n) := by
  have := workspace_bound j phase
  have := storage_bound j dp
  have := (physical_bounds j).2.2.2.2
  have lb : 268*(T.vertices.length*T.vertices.length)≤peakCells T.vertices.length := by unfold peakCells; omega
  dsimp only
  omega
#print axioms live_peak
end P2775Temporal.Scan.Phys
