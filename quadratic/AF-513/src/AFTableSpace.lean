import AFCausalWriteSpace
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (layerRows LayerUnit)

theorem directory_cells_bound (n:Nat) (fs:List Label) (nd:DistinctKeys fs) (cap:trimCap n fs) :
    fs.length≤9*(n+1)*(n+1) := by
  have sub : ∀ z∈fs.map labelTriple,z∈slotRect n n := by
    intro z zm
    obtain ⟨v,vm,rfl⟩:=List.mem_map.mp zm
    have h:=cap v vm
    have q:=(slot_bounds h.1).2
    unfold labelTriple
    exact slot_rect_member n n _ _ _ (by omega) (by omega) (by omega)
  have e:=nodup_subset_le (fs.map labelTriple) _ (triple_nodup fs nd (fun v m=>(cap v m).1)) sub
  rwa [List.length_map,slot_rect_length] at e

theorem source_initial_space {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A):
    (exactSourceInit G s A L).length≤9*(T.vertices.length+1)*(T.vertices.length+1) := by
  have h:trimCap T.vertices.length (exactSourceInit G s A L):=(exact_source_valid G vs ns va ha nmax L eq).1
  unfold exactSourceInit initialAfter at h ⊢
  split at h
  · rename_i z
    rw [if_pos z]
    have b:=whole_fast_labels_size G vs va
    rw [Nat.mul_assoc] at b ⊢
    omega
  · rename_i z
    rw [if_neg z]
    exact directory_cells_bound _ _ (compress_unique _) h

theorem source_event_space {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L):
    e.kept.length≤9*(T.vertices.length+1)*(T.vertices.length+1) ∧
    e.out.length≤9*(T.vertices.length+1)*(T.vertices.length+1) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
  let fs:=exactSourceInit G s A L
  have all:=exact_source_valid G vs ns va ha nmax L eq
  have ev:=all.2.2 e em
  have hi:=(exact_source_event_site G s A L e em).1
  have arg:=source_site_good vs va L eq (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index hi
  have ctx:=source_event_ordinary G vs ns va ha nmax L eq e em
  have b:=exact_site_after_good n (sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index) e.kept arg ctx.1.all
  rw [←source_event_out_actual G s A L e em] at b
  refine ⟨?_,directory_cells_bound n e.out b.1 b.2⟩
  by_cases z:e.index=0
  · have a:=exact_zero_kept n xs wins geom (trueSourceSites n L) fs [] all.1 e em z
    exact Nat.le_trans a.1 (source_initial_space G vs ns va ha nmax L eq)
  · have a:=ev.2.2.2.2 (by omega)
    exact directory_cells_bound n e.kept a.1 ev.1

theorem source_ordinary_final_space {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    (exactSourceFinalPair G s A L).1.length≤9*(T.vertices.length+1)*(T.vertices.length+1) := by
  rw [(source_final_pair_fields G s A L).1]
  cases h:(exactSourceEvents G s A L).getLast? with
  | none=>simpa [h] using source_initial_space G vs ns va ha nmax L eq
  | some e=>
    change e.out.length≤_
    exact (source_event_space G vs ns va ha nmax L eq e (List.mem_of_getLast? h)).2

theorem source_final_label_space {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) :
    (exactSourceFinal G s A L).length≤14537*(T.vertices.length+1)*(T.vertices.length+1) := by
  let n:=T.vertices.length
  let z:=exactSourceFinalPair G s A L
  have a:=source_ordinary_final_space G vs ns va ha nmax L eq
  have b:=source_causal_total_writes G vs ns va ha nmax L eq
  have c:(readInbox z.2 L.units.length).length≤z.2.length:=by simp [readInbox,List.length_filter_le]
  have d:n*n≤(n+1)*(n+1):=Nat.mul_le_mul (by omega) (by omega)
  unfold exactSourceFinal
  dsimp only
  rw [List.length_append]
  change z.1.length+(readInbox z.2 L.units.length).length≤14537*(n+1)*(n+1)
  change z.1.length≤9*(n+1)*(n+1) at a
  change z.2.length≤14528*n*n at b
  rw [Nat.mul_assoc] at a b ⊢
  omega

def gridCells (g:EGrid) (n:Nat) :=
  ((List.range n).map fun l=>((List.range (n-l)).map fun a=>((g[l]?.getD #[])[a]?.getD #[]).size).sum).sum

theorem grid_shape_cells {g:EGrid} {n:Nat} (h:shape g n) :
    gridCells g n≤6*n*n := by
  unfold gridCells
  have q:=map_sum_mono (List.range n)
    (fun l=>((List.range (n-l)).map fun a=>((g[l]?.getD #[])[a]?.getD #[]).size).sum)
    (fun _=>6*n) (fun l lm=>by
      have e:=map_sum_mono (List.range (n-l)) (fun a=>((g[l]?.getD #[])[a]?.getD #[]).size)
        (fun _=>6) (fun a am=>by
          change ((g[l]?.getD #[])[a]?.getD #[]).size≤6
          rw [h.2.2 l (List.mem_range.mp lm) a (List.mem_range.mp am)]
          exact Nat.le_refl _)
      rw [sum_const,List.length_range] at e
      change ((List.range (n-l)).map fun a=>((g[l]?.getD #[])[a]?.getD #[]).size).sum≤6*n
      omega)
  rw [sum_const,List.length_range] at q
  exact q

theorem source_entrance_grid_cells {T:RootedTree} (G:Scan.Adj T) (s:Nat) (A:Holes) :
    gridCells (wholeFastE G s A) (entryN T s A)≤6*(T.vertices.length+3)*(T.vertices.length+3) := by
  have h:shape (wholeFastE G s A) (entryN T s A):=finish_shape (write_shape (new_shape _) _)
  have c:=grid_shape_cells h
  have p:(rearPoints T s A).length≤T.vertices.length:=List.filter_sublist.length_le
  have w:entryN T s A≤T.vertices.length+3:=by unfold entryN;omega
  exact Nat.le_trans c (Nat.mul_le_mul (Nat.mul_le_mul_left 6 w) w)

#print axioms directory_cells_bound
#print axioms source_initial_space
#print axioms source_event_space
#print axioms source_ordinary_final_space
#print axioms source_final_label_space
#print axioms grid_shape_cells
#print axioms source_entrance_grid_cells
end P2775Temporal.AFBridge