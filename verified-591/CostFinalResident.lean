import CostFinalSetup
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

def sideStore (j : Job T W) (i : Nat) :=
  2+4*(binsAt j i W.holes).length+4*(binsAt j i (fun z => !W.holes z)).length

-- Prepay every side bin's old and new allocation at once, even if empty.
theorem side_store (j : Job T W) :
    ((List.range (T.dep W.robot+1)).map (sideStore j)).sum≤10*T.vertices.length := by
  have aux (l : List Nat) (ok : ∀ i∈l, i≤T.dep W.robot) :
      (l.map (sideStore j)).sum≤10*(l.flatMap (visitRow j)).length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have := (bin_size j i (ok i (.head _)) W.holes).1
      have := (bin_size j i (ok i (.head _)) (fun z => !W.holes z)).1
      have : 0<(visitRow j i).length := by simp [visitRow]
      have := ih fun x m => ok x (.tail _ m)
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,sideStore]
      omega
  exact Nat.le_trans (aux _ fun _ m => Nat.le_of_lt_succ (List.mem_range.mp m))
    (Nat.mul_le_mul_left _ (forest_ok j).2.2)
#print axioms side_store

theorem raw_size (j : Job T W) :
    (j.adj.seeds W.robot).length≤3*T.vertices.length := by
  let G := j.adj
  have h := all_forks (G.child_list j.vs) (fun a => (G.rearScan a).1)
    (fun a => (G.rearScan a).2) (fun a m => (G.scanned j.vs j.ns a m).1)
    (fun a m => (G.scanned j.vs j.ns a m).2)
  exact Nat.le_trans (kids_count j).2 (Nat.le_trans h.2.1 h.2.2)
#print axioms raw_size

-- Count each attempted node including duplicate constructions. Even an
-- emplace argument can coexist with every earlier key before rejection.
def nodeCells (b : Vectors) := 6+b.yo.length+b.yf.length
def seenCells (j : Job T W) :=
  ((j.adj.seeds W.robot).map fun z => nodeCells (seedVectors j z)).sum

theorem seen_store (j : Job T W) :
    let n := T.vertices.length
    seenCells j≤3*(n*n)+18*n ∧
    ∀ l : List Seed, l.Sublist (j.adj.seeds W.robot) →
      (l.map fun z => nodeCells (seedVectors j z)).sum≤seenCells j := by
  intro n
  constructor
  · have cap := map_cap (j.adj.seeds W.robot) (fun z => nodeCells (seedVectors j z))
      (n+6) (by
        intro z m
        have := (vector_cap j m).1
        dsimp only [Vectors.sizeY] at this
        dsimp only [nodeCells,n]
        omega)
    apply Nat.le_trans cap
    have h := Nat.mul_le_mul_right (n+6) (raw_size j)
    unfold n at *
    rw [Nat.mul_add (3*_)] at h
    rw [Nat.mul_assoc 3] at h
    omega
  intro l h
  have aux {a b : List Nat} (e : a.Sublist b) : a.sum≤b.sum := by
    induction e with
    | slnil => exact Nat.le_refl _
    | cons => rw [List.sum_cons]; omega
    | cons₂ => rw [List.sum_cons,List.sum_cons]; omega
  exact aux (h.map _)
#print axioms seen_store

def baseSize (j : Job T W) := (j.adj.sideDepths W.holes W.robot ++ [0]).length

theorem base_size (j : Job T W) : baseSize j≤T.vertices.length := by
  unfold baseSize
  rw [(j.adj.base_perm j.vs j.ns j.ha).length_eq,List.length_map]
  exact List.filter_sublist.length_le
#print axioms base_size

def fixedTables (n D K H M : Nat) :=
  2*(K+1)*(K+H+1) + 2*(D+1)*(n+1) + 2*(D+1) + (n+1) + 6*(M*M)

theorem tables_resident {n D K H M : Nat} (d : D<n) (k : K<n) (h : H<n) (m : M≤n) :
    fixedTables n D K H M≤14*(n*n)+3*n+1 := by
  have a := Nat.mul_le_mul (show 2*(K+1)≤2*n by omega) (show K+H+1≤2*n by omega)
  rw [Nat.mul_mul_mul_comm] at a
  have b := Nat.mul_le_mul (show 2*(D+1)≤2*n by omega) (show n+1≤2*n by omega)
  rw [Nat.mul_mul_mul_comm] at b
  have := Nat.mul_le_mul m m
  unfold fixedTables
  omega
#print axioms tables_resident

-- graph payload, graph headers and h, line overlap, tasks and holes,
-- side, where, both lower tables plus outer headers and assign row, init,
-- seen, base and p (including the by-value copy), recursion and fixed locals.
def resident (j : Job T W) :=
  let n := T.vertices.length
  let rs := rows T W.robot W.holes
  graphSlots j+2*n+4*n+2*(T.dep W.robot+2)+
    ((List.range (T.dep W.robot+1)).map (sideStore j)).sum+
    fixedTables n rs.length (rs.map targets).sum (rs.map holes).sum (initWidth T W.robot W.holes)+
    seenCells j+4*baseSize j+prefixLive (baseSize j)+10*(n+1)+64

theorem resident_bound (j : Job T W) :
    let n := T.vertices.length
    resident j≤18*(n*n)+60*n+90 := by
  intro n
  obtain ⟨k,h,_⟩ := capacity_totals j.vs j.va
  have d := Nat.lt_of_le_of_lt (suffix_size _) k
  have w : initWidth T W.robot W.holes≤T.vertices.length := by unfold initWidth; omega
  have := tables_resident d k h w
  have := (graph_scan j).2
  have := side_store j
  have := (seen_store j).1
  have := base_size j
  have := depth_size j.vs
  dsimp only [resident,prefixLive,n]
  omega
#print axioms resident_bound
end P2775Temporal.Scan.Phys
