import AFSliceParking
import AFSourceLayout
namespace P2775Temporal.AFBridge

open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan
open AFZeroSmall (LayerUnit layerRows)

def sourceSide (us : List LayerUnit) (i : Nat) :=
  ((us[i]?.map fun u=>u.station.side).getD []).mergeSort (fun a b:Nat=>decide (a≤b))
def sourcePos (us : List LayerUnit) (i : Nat) := (layerRows (us.take i)).length
def sourceDepth (us : List LayerUnit) (i j : Nat) : Int :=
  ((sourceSide us i).take j).sum
def sourceRemaining (us : List LayerUnit) (term : Layer) (i : Nat) :=
  layerRows (us.drop i)++[term]
def sourceSlice (us : List LayerUnit) (term : Layer) (R : Nat) : Rows.Slice :=
  ⟨R,us.length,sourcePos us,sourceDepth us,fun i=>(sourceSide us i).length,
   fun j=>(((layerRows us)[j]?.map Layer.realHole).getD false),
   fun i=>((sourceRemaining us term i).map holes).sum,
   fun i=>((sourceRemaining us term i).map targets).sum⟩

theorem layer_rows_append (us vs : List LayerUnit) :
    layerRows (us++vs)=layerRows us++layerRows vs := by
  simp [layerRows,List.flatten_append]

theorem source_pos_step (us : List LayerUnit) (i : Nat) (hi:i<us.length) :
    sourcePos us (i+1)=sourcePos us i+us[i].rows.length := by
  unfold sourcePos
  rw [List.take_succ_eq_append_getElem hi,layer_rows_append]
  simp [layerRows]

theorem source_pos_bound (us : List LayerUnit) (i : Nat) :
    sourcePos us i≤(layerRows us).length := by
  have e:=layer_rows_append (us.take i) (us.drop i)
  rw [List.take_append_drop] at e
  have z:=congrArg List.length e
  simp [sourcePos] at z ⊢
  omega

theorem source_depth_delta (us : List LayerUnit) (i j : Nat) (hj:j<(sourceSide us i).length) :
    (sourceSlice us term R).depth i (j+1)-(sourceSlice us term R).depth i j =
      ((sourceSide us i)[j]:Int) := by
  change sourceDepth us i (j+1)-sourceDepth us i j=_
  unfold sourceDepth
  rw [List.take_succ_eq_append_getElem hj,Scan.Phys.sum_append]
  simp
  omega

theorem source_side_sorted (us : List LayerUnit) (i : Nat) :
    (sourceSide us i).Pairwise (·≤·) := by
  unfold sourceSide
  have h:=List.sorted_mergeSort (le:=fun a b:Nat=>decide (a≤b))
    (by simp;intros;omega) (by simp;intros;omega) ((us[i]?.map fun u=>u.station.side).getD [])
  simpa using h

theorem source_side_length (us : List LayerUnit) (i : Nat) (i0:i<us.length) :
    (sourceSide us i).length=us[i].station.side.length := by simp [sourceSide,List.getElem?_eq_getElem i0,List.length_mergeSort]

theorem source_side_count (us : List LayerUnit) (term : Layer) (R i : Nat) (hi:i≤us.length) :
    Rows.sideCount (sourceSlice us term R) i=((us.take i).map (fun u=>u.station.side.length)).sum := by
  induction i with
  | zero=>simp [Rows.sideCount]
  | succ i ih=>
    rw [Rows.sideCount,ih (by omega),List.take_succ_eq_append_getElem (by omega : i<us.length),List.map_append,Scan.Phys.sum_append]
    change ((List.take i us).map (fun u=>u.station.side.length)).sum+(sourceSide us i).length=_
    rw [source_side_length us i (by omega)]
    simp

theorem unit_mass_split (us : List LayerUnit) :
    (us.map LayerUnit.weight).sum=(layerRows us).length+(us.map (fun u=>u.station.side.length)).sum := by
  induction us with
  | nil=>rfl
  | cons u us ih=>
    change u.weight+(us.map LayerUnit.weight).sum=(u.rows++layerRows us).length+
      (u.station.side.length+(us.map (fun u=>u.station.side.length)).sum)
    rw [ih,List.length_append]
    unfold LayerUnit.weight
    omega

theorem source_slice_ok (us : List LayerUnit) (term : Layer) (R : Nat)
    (rn:R≤us.length) (mass:(us.map LayerUnit.weight).sum≤1000)
    (depth:∀ u∈us,∀ d∈u.station.side,d≤1000) :
    Rows.SliceOK (sourceSlice us term R) := by
  have m:=unit_mass_split us
  refine ⟨rn,?_,?_,?_,?_,?_⟩
  · intro i _
    change sourcePos us i≤1000
    have e:=source_pos_bound us i
    omega
  · intro i hi
    change sourcePos us i<sourcePos us (i+1)
    have e:=source_pos_step us i hi
    have p:0<us[i].rows.length := by simp [LayerUnit.rows]
    omega
  · change sourcePos us us.length-sourcePos us 0+Rows.sideCount (sourceSlice us term R) us.length≤1000
    rw [source_side_count us term R us.length (by omega)]
    simp [sourcePos]
    omega
  · intro i hi j hj
    change j<(sourceSide us i).length at hj
    rw [Rows.dep,source_depth_delta us i j hj]
    have p:(sourceSide us i)[j]∈us[i].station.side := by
      have q:=(List.mergeSort_perm ((us[i]?.map fun u=>u.station.side).getD []) (fun a b:Nat=>decide (a≤b))).mem_iff.mp (List.getElem_mem hj)
      simpa [List.getElem?_eq_getElem hi] using q
    exact ⟨by omega,by have e:=depth us[i] (List.getElem_mem hi) _ p;omega⟩
  · intro i hi j k jk hk
    change k<(sourceSide us i).length at hk
    have hj:j<(sourceSide us i).length:=by omega
    rw [Rows.dep,Rows.dep,source_depth_delta us i j hj,source_depth_delta us i k hk]
    by_cases eq:j=k
    · simp [eq]
    · exact Int.ofNat_le.mpr (List.pairwise_iff_getElem.mp (source_side_sorted us i) j k hj hk (by omega))

#print axioms layer_rows_append
#print axioms source_pos_step
#print axioms source_pos_bound
#print axioms source_depth_delta
#print axioms source_side_sorted
#print axioms source_side_count
#print axioms unit_mass_split
#print axioms source_slice_ok

theorem source_layout_mass (L : AFSourceLayout.Layout) :
    (L.units.map LayerUnit.weight).sum≤(L.rows.map AFShort.localWeight).sum := by
  have eq (us : List LayerUnit) (h:∀ u∈us,u.real) :
      (us.map LayerUnit.weight).sum=((layerRows us).map AFShort.localWeight).sum := by
    induction us with
    | nil=>rfl
    | cons u us ih=>
      change u.weight+(us.map LayerUnit.weight).sum=((u.rows++layerRows us).map AFShort.localWeight).sum
      rw [List.map_append,Scan.Phys.sum_append,AFHighSource.layer_unit_weight u (h u (by simp))]
      rw [ih (fun u m=>h u (by simp [m]))]
  rw [eq L.units L.unitsReal,AFSourceLayout.rows_eq L]
  simp only [List.map_append,Scan.Phys.sum_append]
  omega

theorem source_row_depth_bound {T : RootedTree} {s : Nat} {A : Holes} (r : Layer)
    (rm:r∈rows T s A) : ∀ d∈r.side,d≤T.vertices.length := by
  obtain ⟨i,im,rfl⟩:=List.mem_map.mp rm
  intro d m
  change d∈(sideHoles T s A i).map (radial T s) at m
  obtain ⟨v,vm,rfl⟩:=List.mem_map.mp m
  exact Scan.dist_size T _ _

theorem source_unit_row_mem (L : AFSourceLayout.Layout) (u : LayerUnit) (m:u∈L.units) :
    u.station∈L.rows := by
  rw [AFSourceLayout.rows_eq L]
  have r:u.station∈u.rows:=by simp [LayerUnit.rows]
  have flat:u.station∈layerRows L.units := by
    unfold layerRows
    exact List.mem_flatten.mpr ⟨u.rows,List.mem_map.mpr ⟨u,m,rfl⟩,r⟩
  simp [flat]

theorem source_slice_on_tree {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) (l r : Nat) (lr:l≤r) (endBound:r≤L.units.length) :
    Rows.SliceOK (sourceSlice (L.units.drop l) L.terminal (r-l)) := by
  have cap:=Scan.capacity_totals (A:=A) vs va
  dsimp only at cap
  have m:=source_layout_mass L
  rw [eq] at m
  have e:=sublist_nat_sum ((List.drop_sublist l L.units).map LayerUnit.weight)
  have ms:((L.units.drop l).map LayerUnit.weight).sum≤1000 := by
    unfold AFShort.localWeight at m
    omega
  apply source_slice_ok (L.units.drop l) L.terminal (r-l) (by simp;omega) ms
  intro u um d dm
  have rm:=source_unit_row_mem L u (List.mem_of_mem_drop um)
  rw [eq] at rm
  exact Nat.le_trans (source_row_depth_bound u.station rm d dm) nmax

theorem source_remaining_sublist (L : AFSourceLayout.Layout) (l i : Nat) :
    (sourceRemaining (L.units.drop l) L.terminal i).Sublist L.rows := by
  unfold sourceRemaining
  rw [List.drop_drop,AFSourceLayout.rows_eq L]
  have e:=layer_rows_append (L.units.take (l+i)) (L.units.drop (l+i))
  rw [List.take_append_drop] at e
  rw [e]
  simp only [List.append_assoc]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)

theorem source_slice_caps {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) (l r i : Nat) :
    (sourceSlice (L.units.drop l) L.terminal (r-l)).holes i≤(T.vertices.length:Int) ∧
    (sourceSlice (L.units.drop l) L.terminal (r-l)).tasks i≤(T.vertices.length:Int) := by
  have cap:=Scan.capacity_totals (A:=A) vs va
  dsimp only at cap
  have sub:=source_remaining_sublist L l i
  rw [eq] at sub
  have a:=sublist_nat_sum (sub.map holes)
  have b:=sublist_nat_sum (sub.map targets)
  change (((sourceRemaining (L.units.drop l) L.terminal i).map holes).sum:Int)≤(T.vertices.length:Int) ∧
      (((sourceRemaining (L.units.drop l) L.terminal i).map targets).sum:Int)≤(T.vertices.length:Int)
  omega

#print axioms source_layout_mass
#print axioms source_row_depth_bound
#print axioms source_unit_row_mem
#print axioms source_slice_on_tree
#print axioms source_remaining_sublist
#print axioms source_slice_caps

theorem source_rows_split (us : List LayerUnit) (i : Nat) (hi:i<us.length) :
    layerRows us=layerRows (us.take i)++us[i].rows++layerRows (us.drop (i+1)) := by
  calc
    layerRows us=layerRows (us.take i++us.drop i):=by rw [List.take_append_drop]
    _=layerRows (us.take i)++us[i].rows++layerRows (us.drop (i+1)):=by
      rw [layer_rows_append,List.drop_eq_getElem_cons hi]
      change layerRows (us.take i)++(us[i].rows++layerRows (us.drop (i+1)))=_
      rw [List.append_assoc]

theorem source_white_index (us : List LayerUnit) (term : Layer) (R i j : Nat)
    (hi:i<us.length) (hj:j<us[i].rows.length) :
    (sourceSlice us term R).white (sourcePos us i+j)=us[i].rows[j].realHole := by
  have spl:=source_rows_split us i hi
  change ((layerRows us)[sourcePos us i+j]?.map Layer.realHole).getD false=_
  rw [spl,List.append_assoc,List.getElem?_append_right (by unfold sourcePos;omega)]
  have eq:sourcePos us i+j-(layerRows (us.take i)).length=j:=by unfold sourcePos;omega
  rw [eq,List.getElem?_append_left hj,List.getElem?_eq_getElem hj]
  rfl

theorem white_flags_exact (us : List LayerUnit) (term : Layer) (R i : Nat) (hi:i<us.length) :
    ((List.range' (sourcePos us i) us[i].rows.length).map (sourceSlice us term R).white)
        = us[i].rows.map Layer.realHole := by
  apply List.ext_getElem?
  intro j
  by_cases hj:j<us[i].rows.length
  · rw [List.getElem?_map,List.getElem?_map,List.getElem?_range' hj,List.getElem?_eq_getElem hj]
    change some ((sourceSlice us term R).white (sourcePos us i+1*j))=some (us[i].rows[j].realHole)
    rw [Nat.one_mul,source_white_index us term R i j hi hj]
  · rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
    rfl

theorem source_centres_count (us : List LayerUnit) (term : Layer) (R i : Nat) (hi:i<us.length) :
    (Rows.centresOf (sourceSlice us term R) i).length=(us[i].rows.countP Layer.realHole) := by
  unfold Rows.centresOf
  rw [List.length_map]
  change ((List.range' (sourcePos us i) (sourcePos us (i+1)-sourcePos us i)).filter (sourceSlice us term R).white).length=_
  rw [source_pos_step us i hi,Nat.add_sub_cancel_left,←List.countP_eq_length_filter]
  have eq:=congrArg (List.countP (fun x:Bool=>x)) (white_flags_exact us term R i hi)
  simp only [List.countP_map,Function.comp_def] at eq
  exact eq

def unitHoles (u : LayerUnit) := u.rows.countP Layer.realHole+u.station.side.length

theorem source_both_count (us : List LayerUnit) (term : Layer) (R i : Nat) (hi:i<us.length) :
    (Rows.both (Rows.stations (sourceSlice us term R)) i).length=unitHoles us[i] := by
  unfold Rows.both
  rw [Rows.join_size]
  change (Rows.centresOf (sourceSlice us term R) i).length+(Rows.sideOf (sourceSlice us term R) i).length=_
  rw [source_centres_count us term R i hi]
  have a:(Rows.sideOf (sourceSlice us term R) i).length=(sourceSide us i).length:=by simp [Rows.sideOf,sourceSlice]
  rw [a,source_side_length us i hi]
  rfl

theorem source_window_count (us : List LayerUnit) (term : Layer) (R i m : Nat) (bound:i+m≤us.length) :
    (Rows.window (Rows.stations (sourceSlice us term R)) i m).length=
      (((us.drop i).take m).map unitHoles).sum := by
  induction m with
  | zero=>simp [Rows.window]
  | succ m ih=>
    rw [Rows.window,Rows.join_size,ih (by omega)]
    have im:i+m<us.length:=by omega
    have mi:m<(us.drop i).length:=by simp;omega
    rw [source_both_count us term R (i+m) im,List.take_succ_eq_append_getElem mi,List.map_append,Scan.Phys.sum_append]
    have e:(us.drop i)[m]=us[i+m] := by
      have d:=List.getElem?_drop (xs:=us) (i:=i) (j:=m)
      rw [List.getElem?_eq_getElem mi,List.getElem?_eq_getElem im] at d
      exact Option.some.inj d
    simp [e]

theorem source_win_count (us : List LayerUnit) (term : Layer) (R i : Nat) (hi:i<R) (rn:R≤us.length) :
    (Rows.win (Rows.make (sourceSlice us term R)) i).length=
      (((us.drop i).take 6).map unitHoles).sum := by
  unfold Rows.win Rows.width
  change (Rows.window (Rows.stations (sourceSlice us term R)) i
    (if i=R then 0 else min 6 (us.length-i))).length=_
  rw [if_neg (by omega : i≠R),source_window_count]
  · have e:((us.drop i).take (min 6 (us.length-i)))=(us.drop i).take 6 := by
      by_cases b:6≤us.length-i
      · simp [Nat.min_eq_left b]
      · have e:us.length-i≤6:=by omega
        have len:(us.drop i).length=us.length-i:=List.length_drop
        rw [Nat.min_eq_right e,←len,List.take_length]
        exact (List.take_of_length_le (by omega)).symm
    rw [e]
  · omega

#print axioms source_rows_split
#print axioms source_white_index
#print axioms white_flags_exact
#print axioms source_centres_count
#print axioms source_both_count
#print axioms source_window_count
#print axioms source_win_count

theorem unit_holes_eq (u : LayerUnit) (h:u.real) :
    unitHoles u=(u.rows.map holes).sum := by
  have eq (rs : List Layer) (h:∀ r∈rs,r.side=[]) :
      rs.countP Layer.realHole=(rs.map holes).sum := by
    induction rs with
    | nil=>rfl
    | cons a rs ih=>
      have e:=h a (by simp)
      have q:=ih (fun r m=>h r (by simp [m]))
      by_cases b:a.realHole=true <;> simp [List.countP_cons,b,holes,e,q,Nat.add_comm]
  have e:=eq u.corridor (fun r m=>(h.2.2 r m).2.2)
  unfold unitHoles LayerUnit.rows
  simp only [List.map_cons,List.sum_cons,List.countP_cons,holes]
  rw [e]
  by_cases b:u.station.realHole=true <;> simp [b] <;> omega

theorem unit_holes_total (us : List LayerUnit) (real:∀ u∈us,u.real) :
    (us.map unitHoles).sum=((layerRows us).map holes).sum := by
  induction us with
  | nil=>rfl
  | cons u us ih=>
    change unitHoles u+(us.map unitHoles).sum=((u.rows++layerRows us).map holes).sum
    rw [List.map_append,Scan.Phys.sum_append,←unit_holes_eq u (real u (by simp)),ih (fun u m=>real u (by simp [m]))]

theorem layout_holes_total (L : AFSourceLayout.Layout) :
    (L.units.map unitHoles).sum≤(L.rows.map holes).sum := by
  rw [unit_holes_total L.units L.unitsReal,AFSourceLayout.rows_eq L]
  simp only [List.map_append,Scan.Phys.sum_append]
  omega

theorem window_at (k : Nat) (xs : List Nat) (i : Nat) (hi:i<xs.length) :
    (windows k xs)[i]?=some (((xs.drop i).take k).sum) := by
  induction xs generalizing i with
  | nil=>simp at hi
  | cons x xs ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      exact ih i (by simp at hi;omega)

def layoutWeights (L : AFSourceLayout.Layout) := L.units.map LayerUnit.weight
def layoutWins (L : AFSourceLayout.Layout) := windows 6 (L.units.map unitHoles)
def layoutSchedule (n : Nat) (L : AFSourceLayout.Layout) :=
  List.zipWith (fun u th=>SchedUnit.mk u.weight th (unitHoles u)) L.units (thresholds n (layoutWeights L))
def layoutSlice (L : AFSourceLayout.Layout) (t : Ticket) :=
  sourceSlice (L.units.drop t.2.2.1) L.terminal (t.2.2.2-t.2.2.1)

theorem layout_schedule_length (n : Nat) (L : AFSourceLayout.Layout) :
    (layoutSchedule n L).length=L.units.length := by simp [layoutSchedule,layoutWeights,List.length_zipWith,thresholds_length]

theorem layout_schedule_fields (n : Nat) (L : AFSourceLayout.Layout) (i : Nat) (hi:i<L.units.length) :
    ∃ t, (layoutSchedule n L)[i]?=some t ∧ t.w=L.units[i].weight ∧ t.holes=unitHoles L.units[i] ∧
      (thresholds n (layoutWeights L))[i]?=some t.T := by
  have h:i<(thresholds n (layoutWeights L)).length:=by simpa [thresholds_length,layoutWeights] using hi
  let z:=(thresholds n (layoutWeights L))[i]
  have e:(thresholds n (layoutWeights L))[i]?=some z:=List.getElem?_eq_getElem h
  refine ⟨⟨L.units[i].weight,z,unitHoles L.units[i]⟩,?_,rfl,rfl,e⟩
  simp [layoutSchedule,List.getElem?_zipWith,List.getElem?_eq_getElem hi,e]

theorem layout_schedule_maps (n : Nat) (L : AFSourceLayout.Layout) :
    (layoutSchedule n L).map SchedUnit.w=layoutWeights L ∧
    (layoutSchedule n L).map SchedUnit.T=thresholds n (layoutWeights L) ∧
    (layoutSchedule n L).map SchedUnit.holes=L.units.map unitHoles := by
  have e (f : SchedUnit→Nat) (ys : List Nat) (len:ys.length=L.units.length)
      (p:∀ i, i<L.units.length→∃ t,(layoutSchedule n L)[i]?=some t ∧ ys[i]?=some (f t)) :
      (layoutSchedule n L).map f=ys := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    by_cases h:i<L.units.length
    · obtain ⟨t,e,v⟩:=p i h
      rw [e,v]
      rfl
    · rw [List.getElem?_eq_none (by rw [layout_schedule_length];omega),List.getElem?_eq_none (by omega)]
      rfl
  refine ⟨e SchedUnit.w (layoutWeights L) (by simp [layoutWeights]) ?_,
    e SchedUnit.T (thresholds n (layoutWeights L)) (by simp [thresholds_length,layoutWeights]) ?_,
    e SchedUnit.holes (L.units.map unitHoles) (by simp) ?_⟩
  · intro i h
    obtain ⟨t,tm,w,_,_⟩:=layout_schedule_fields n L i h
    exact ⟨t,tm,by simp [layoutWeights,List.getElem?_map,List.getElem?_eq_getElem h,w]⟩
  · intro i h
    obtain ⟨t,tm,_,_,e⟩:=layout_schedule_fields n L i h
    exact ⟨t,tm,e⟩
  · intro i h
    obtain ⟨t,tm,_,w,_⟩:=layout_schedule_fields n L i h
    exact ⟨t,tm,by simp [List.getElem?_map,List.getElem?_eq_getElem h,w]⟩

theorem layout_window_exact (L : AFSourceLayout.Layout) (l r i : Nat) (bound:r≤L.units.length)
    (hi:i<r-l) :
    (Rows.win (Rows.make (sourceSlice (L.units.drop l) L.terminal (r-l))) i).length=
       (layoutWins L).getD (l+i) 0 := by
  have rn:r-l≤(L.units.drop l).length:=by simp;omega
  have e:=source_win_count (L.units.drop l) L.terminal (r-l) i hi rn
  rw [e,List.drop_drop]
  unfold layoutWins List.getD
  have lim:l+i<(L.units.map unitHoles).length:=by simp;omega
  rw [window_at 6 _ (l+i) lim]
  simp [←List.map_drop,←List.map_take]

theorem layout_schedule_real_bounds {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    wins.length=xs.length ∧ (xs.map SchedUnit.w).sum≤n ∧ (xs.map SchedUnit.T).sum≤88*n ∧
      xs.length≤n ∧ wins.sum≤6*n ∧ (∀ u∈xs,1≤u.w) ∧
      xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let ws:=layoutWeights L
  let wins:=layoutWins L
  have cap:=Scan.capacity_totals (A:=A) vs va
  dsimp only at cap
  have m:=source_layout_mass L
  rw [eq] at m
  have hm:ws.sum≤n:=by
    unfold AFShort.localWeight at m
    change (L.units.map LayerUnit.weight).sum≤T.vertices.length
    omega
  have lh:=layout_holes_total L
  rw [eq] at lh
  have msum: (L.units.map unitHoles).sum≤n:=by omega
  have p:∀ u∈xs,1≤u.w := by
    intro u um
    obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp um
    have e:i<L.units.length:=by rwa [←layout_schedule_length n L]
    obtain ⟨t,tm,w,_,_⟩:=layout_schedule_fields n L i e
    have eqt:xs[i]=t := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans tm)
    rw [eqt,w]
    simp [LayerUnit.weight,LayerUnit.rows]
    omega
  have leSum (zs : List SchedUnit) (p:∀ u∈zs,1≤u.w) : zs.length≤(zs.map SchedUnit.w).sum := by
    induction zs with
    | nil=>simp
    | cons u us ih=>
      have h:=p u (by simp)
      have z:=ih (fun u m=>p u (by simp [m]))
      simp
      omega
  have lc:=leSum xs p
  have maps:=layout_schedule_maps n L
  have hlen:xs.length=L.units.length:=layout_schedule_length n L
  change (xs.map SchedUnit.w)=ws ∧ _ at maps
  rw [maps.1] at lc
  have wsum:=window_sum_bound 6 (L.units.map unitHoles)
  have tbound:=threshold_bound n ws (by change (L.units.map LayerUnit.weight).length≤n; simp;omega) hm
  change wins.length=xs.length ∧ (xs.map SchedUnit.w).sum≤n ∧ (xs.map SchedUnit.T).sum≤88*n ∧ xs.length≤n ∧ wins.sum≤6*n ∧ (∀ u∈xs,1≤u.w) ∧ xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w)
  refine ⟨by simp [wins,layoutWins,window_length,hlen],by rw [maps.1];exact hm,
    by rw [maps.2.1];exact tbound,by omega,?_,p,by rw [maps.1];exact maps.2.1⟩
  change (windows 6 (L.units.map unitHoles)).sum≤6*n
  omega

#print axioms unit_holes_eq
#print axioms unit_holes_total
#print axioms layout_holes_total
#print axioms window_at
#print axioms layout_schedule_length
#print axioms layout_schedule_fields
#print axioms layout_schedule_maps
#print axioms layout_window_exact
#print axioms layout_schedule_real_bounds

theorem layout_slice_geom {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t : Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L)) :
    SliceTicketGood T.vertices.length (layoutWins L) t (layoutSlice L t) := by
  have q:=ticket_first_bound T.vertices.length (layoutSchedule T.vertices.length L) t tm
  rw [layout_schedule_length] at q
  refine ⟨source_slice_on_tree vs va nmax L eq t.2.2.1 t.2.2.2 (by omega) q.2,rfl,?_,?_⟩
  · exact (source_slice_caps vs va L eq _ _ _).1
  · intro i il ir
    exact layout_window_exact L t.2.2.1 t.2.2.2 i q.2 ir

theorem layout_slice_capacity {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) (t : Ticket) (i : Nat) :
    (layoutSlice L t).holes i≤(T.vertices.length:Int) ∧
    (layoutSlice L t).tasks i≤(T.vertices.length:Int) :=
  source_slice_caps vs va L eq _ _ _

theorem layout_slice_gap_bound (n : Nat) (L : AFSourceLayout.Layout) (t : Ticket)
    (tm:t∈allTickets n (layoutSchedule n L))
    (non:t.2.2.1+1<t.2.2.2) :
    ∀ d∈sliceGaps (layoutSlice L t),8*d<t.2.1 := by
  have maps:=layout_schedule_maps n L
  have actual:(layoutSchedule n L).map SchedUnit.T=thresholds n ((layoutSchedule n L).map SchedUnit.w) := by rw [maps.1];exact maps.2.1
  have cap:=ticket_first_bound n (layoutSchedule n L) t tm
  rw [layout_schedule_length] at cap
  apply ticket_slice_light n (layoutSchedule n L) t (layoutSlice L t) actual tm non rfl
  intro i hi u rd
  change i<t.2.2.2-t.2.2.1 at hi
  have i0:i<(L.units.drop t.2.2.1).length:=by simp;omega
  have j0:t.2.2.1+i<L.units.length:=by omega
  have d0:=source_pos_step (L.units.drop t.2.2.1) i i0
  have eq₀:(L.units.drop t.2.2.1)[i]=L.units[t.2.2.1+i] := by
    have z:=List.getElem?_drop (xs:=L.units) (i:=t.2.2.1) (j:=i)
    rw [List.getElem?_eq_getElem i0,List.getElem?_eq_getElem j0] at z
    exact Option.some.inj z
  obtain ⟨v,vm,vw,_,_⟩:=layout_schedule_fields n L (t.2.2.1+i) j0
  rw [rd] at vm
  have e:u=v:=Option.some.inj vm
  change sourcePos (L.units.drop t.2.2.1) (i+1)-sourcePos (L.units.drop t.2.2.1) i≤u.w
  rw [d0,Nat.add_sub_cancel_left,eq₀,e,vw]
  unfold LayerUnit.weight
  omega

#print axioms layout_slice_geom
#print axioms layout_slice_capacity
#print axioms layout_slice_gap_bound

end P2775Temporal.AFBridge