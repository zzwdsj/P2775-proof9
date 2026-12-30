import CostFinalVector
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

def graphSlots (j : Job T W) := (T.vertices.map fun u => (j.adj.g u).length).sum

theorem graph_scan (j : Job T W) :
    graphSlots j+3*T.vertices.length=forestWork j ∧
    graphSlots j≤T.vertices.length*T.vertices.length := by
  have p : (visitForest j).Perm T.vertices := same_points (forest_ok j).1 T.nd
    (fun _ => ⟨fun m => (forest_ok j).2.1 m,fun m => forest_covers j m⟩)
  have aux (l : List Nat) : (l.map fun u => (j.adj.g u).length).sum+3*l.length =
      walkBill j.adj.g l := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [walkBill,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
  refine ⟨(aux T.vertices).trans (perm_bill (p.symm.map _)),?_⟩
  apply map_cap
  intro u m
  exact distinct_length (j.adj.nd _ m) fun v h => ((j.adj.edges _ m v).mp h).2.1
#print axioms graph_scan

def binsAt (j : Job T W) (i : Nat) (A : Holes) :=
  sideArray j.adj.g (ascent T W.robot) T.vertices.length (T.dep W.robot) i A

theorem bin_size (j : Job T W) (i : Nat) (hi : i≤T.dep W.robot) (A : Holes) :
    (binsAt j i A).length≤(visitRow j i).length ∧
    (binsAt j i A).length≤T.vertices.length := by
  have e := (j.adj.side_perm j.vs hi A).length_eq
  rw [List.length_map] at e
  have a := (j.adj.side_vertices j.vs hi).length_eq
  have b : (T.vertices.filter (fun x => A x && atSide T W.robot i x)).length ≤
      (T.vertices.filter (atSide T W.robot i)).length := by
    rw [← List.filter_filter]
    exact List.filter_sublist.length_le
  unfold binsAt visitRow
  rw [List.length_cons,e]
  exact ⟨by omega,List.filter_sublist.length_le⟩
#print axioms bin_size

def sideLife (j : Job T W) (i : Nat) :=
  life 0 (binsAt j i W.holes).length + life 0 (binsAt j i fun z => !W.holes z).length

theorem sides_life (j : Job T W) :
    ((List.range (T.dep W.robot+1)).map (sideLife j)).sum≤16*T.vertices.length := by
  have aux (l : List Nat) (ok : ∀ i∈l, i≤T.dep W.robot) :
      (l.map (sideLife j)).sum≤16*(l.flatMap (visitRow j)).length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have step (A : Holes) : life 0 (binsAt j i A).length≤8*(visitRow j i).length := by
        have := (vector_life 0 (binsAt j i A).length).1
        have := (bin_size j i (ok i (.head _)) A).1
        have pos : 0<(visitRow j i).length := by simp [visitRow]
        omega
      have := step W.holes
      have := step (fun z => !W.holes z)
      have := ih fun x m => ok x (.tail _ m)
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,sideLife]
      omega
  exact Nat.le_trans (aux _ fun _ m => Nat.le_of_lt_succ (List.mem_range.mp m))
    (Nat.mul_le_mul_left _ (forest_ok j).2.2)
#print axioms sides_life

def tableFee (_j : Job T W) :=
  let rs := rows T W.robot W.holes
  tableWork T.vertices.length rs.length (rs.map targets).sum (rs.map holes).sum
    (decide (80≤T.vertices.length))

def searchLog (j : Job T W) (p : Nat) :=
  pathTicks j.adj.g T.root (T.vertices.length+T.vertices.length) W.robot p []

-- Graph/h allocation, extraction, release, path operations and all_of,
-- side element lifetimes, backwards suffix iterations, outer LB headers,
-- table initialization, update and release. Last term includes fixed exits.
def frontFee (j : Job T W) (p : Nat) :=
  let l := searchLog j p
  let n := T.vertices.length
  let v := lineVec l
  3*graphSlots j+6*n+l.length+2*v.moved+v.size+
    (((List.range (T.dep W.robot+1)).map (ascent T W.robot)).takeWhile W.holes).length+1

def setupFee (j : Job T W) (p : Nat) :=
  frontFee j p + (setupTicks j).length +
    ((List.range (T.dep W.robot+1)).map (sideLife j)).sum+
    12*(T.dep W.robot+2)+tableFee j+8

theorem setup_fee (j : Job T W) (p : Nat) :
    setupFee j p≤16*(2*forestWork j+tableFee j) := by
  let l := searchLog j p
  have eq : searchLog j p=l++[] := (List.append_nil _).symm
  obtain ⟨a,_,b,_,_⟩ := early_path j p l [] eq
  obtain ⟨u,v,m,_⟩ := line_buffers j p l [] eq
  have side := (side_prefix j _ [] (List.append_nil _).symm).1
  have first := (List.takeWhile_sublist (l:=(List.range (T.dep W.robot+1)).map (ascent T W.robot)) W.holes).length_le
  rw [List.length_map,List.length_range] at first
  have := List.length_pos_of_mem T.root_mem
  have := (graph_scan j).1
  have := sides_life j
  have := depth_size j.vs
  dsimp only [setupFee,frontFee]
  unfold l at *
  omega
#print axioms setup_fee
end P2775Temporal.Scan.Phys
