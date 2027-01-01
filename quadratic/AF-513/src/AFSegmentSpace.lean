import AFTableSpace
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (layerRows LayerUnit)

theorem actual_slice_mass_bound {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L)) :
    let S:=layoutSlice L t
    Rows.mass (Rows.stations S) S.N≤T.vertices.length ∧ S.pos S.N≤T.vertices.length ∧ S.N≤T.vertices.length := by
  let n:=T.vertices.length
  let us:=L.units.drop t.2.2.1
  let S:=layoutSlice L t
  have ok:Rows.SliceOK S:=(layout_slice_geom vs va nmax L eq t tm).1
  have mass:=source_layout_mass L
  rw [eq] at mass
  have c:=Scan.capacity_totals (A:=A) vs va
  dsimp only at c
  unfold AFShort.localWeight at mass
  have q:=sublist_nat_sum ((List.drop_sublist t.2.2.1 L.units).map LayerUnit.weight)
  have b:(us.map LayerUnit.weight).sum≤n:=by dsimp [us,n];omega
  have size:=unit_mass_split us
  have pos:S.pos S.N=(layerRows us).length:=by
    change (layerRows (us.take us.length)).length=_
    rw [List.take_length]
  have start:S.pos 0=0:=rfl
  have count:Rows.sideCount S S.N=(us.map (fun u=>u.station.side.length)).sum:=by
    change Rows.sideCount (sourceSlice us L.terminal (t.2.2.2-t.2.2.1)) us.length=_
    rw [source_side_count us L.terminal _ us.length (by omega),List.take_length]
  have sc:=Rows.slice_mass ok S.N (by omega)
  rw [start,pos,count] at sc
  have bounds:=ticket_first_bound n (layoutSchedule n L) t tm
  have ul:(L.units).length≤n:=by
    have p:=layout_schedule_real_bounds vs va L eq
    simpa [layout_schedule_length] using p.2.2.2.1
  have nu:S.N=us.length:=rfl
  change Rows.mass (Rows.stations S) S.N≤n∧S.pos S.N≤n∧S.N≤n
  have m:us.length≤L.units.length:=(List.drop_sublist _ _).length_le
  refine ⟨by omega,by rw [pos];omega,by omega⟩

def rowTapeCells (b:Rows.Block) (i:Nat) :=
  3*((Rows.past b.f i).length+(Rows.win b i).length)+4

def blockTapeCells (b:Rows.Block) :=
  ((List.range (b.R+1)).map (rowTapeCells b)).sum

theorem row_tape_cells_exact (b:Rows.Block) (i:Nat) :
    rowTapeCells b i =
      ((Rows.past b.f i).length+1)+((Rows.win b i).length+1)+
      2*((Rows.past b.f i).length+(Rows.win b i).length+1) := by unfold rowTapeCells;omega

theorem block_tape_cells_bound (b:Rows.Block) (n:Nat)
    (range:b.R≤b.N) (cap:b.N≤n) (mass:Rows.mass b.f b.N≤n) :
    blockTapeCells b≤(n+1)*(3*n+4) := by
  have each:∀ i∈List.range (b.R+1),rowTapeCells b i≤3*n+4:=by
    intro i im
    have le:i≤b.R:=by have t:=List.mem_range.mp im;omega
    have next:i+Rows.width b i≤b.N:=by
      unfold Rows.width
      split
      · omega
      · have p:=Nat.min_le_right 6 (b.N-i);omega
    have w:=Rows.mass_window b.f i (Rows.width b i)
    have mo:=Rows.mass_mono b.f next
    change Rows.H b.f i+(Rows.past b.f i).length+(Rows.window b.f i (Rows.width b i)).length=Rows.mass b.f (i+Rows.width b i) at w
    unfold rowTapeCells Rows.win
    omega
  unfold blockTapeCells
  have x:=map_sum_mono (List.range (b.R+1)) (rowTapeCells b) (fun _=>3*n+4) each
  rw [sum_const,List.length_range] at x
  exact Nat.le_trans x (by rw [Nat.mul_comm (3*n+4) (b.R+1)]; apply Nat.mul_le_mul_right;omega)

theorem source_row_tape_space {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L)):
    blockTapeCells (Rows.make (layoutSlice L t))≤(T.vertices.length+1)*(3*T.vertices.length+4) := by
  have h:=actual_slice_mass_bound vs va nmax L eq t tm
  have ok:=(layout_slice_geom vs va nmax L eq t tm).1
  exact block_tape_cells_bound _ _ ok.finish h.2.2 h.1

theorem ticket_inventory_bound (n:Nat) (xs:List SchedUnit) (t:Ticket) (tm:t∈allTickets n xs) :
    t.2.1≤n := by
  obtain ⟨K,km,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨b,bm,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨k,kk,rfl⟩:=List.mem_map.mp tm
  have kp:1≤K ∧ K≤n:=(scale_props n).1 K km
  have z:=(inventory_in_span n K k kp.1 kp.2).mp kk
  change k≤n
  omega

def parkingSequenceCells (t:Ticket) (S:Rows.Slice) :=
    ((List.range' 2 (t.2.1-2)).map (fun (a:Nat)=>((sliceParking t S).seq (a:Int)).length)).sum

theorem parking_sequence_cells_exact (t:Ticket) (S:Rows.Slice) (geo:ParkingGeometry t.2.1 (sliceGaps S).sum
    ((stationsFrom 0 (sliceGaps S)).getLast?.getD 0) (stationsFrom 0 (sliceGaps S))) :
    parkingSequenceCells t S≤2*t.2.1+2*(sliceGaps S).sum := by
  unfold parkingSequenceCells
  rw [show ((List.range' 2 (t.2.1-2)).map fun (a:Nat)=>((sliceParking t S).seq (a:Int)).length)=
      ((List.range' 2 (t.2.1-2)).map fun a=>(parkRow t.2.1 (sliceGaps S).sum
        ((stationsFrom 0 (sliceGaps S)).getLast?.getD 0) (stationsFrom 0 (sliceGaps S)) a).length) from by
    apply List.map_congr_left
    intro a am
    obtain ⟨i,im,ea⟩:=List.mem_range'.mp am
    have k:=geo.k8
    unfold sliceParking makeParking makeParkSequence
    dsimp only
    rw [if_pos (show 2≤(a:Int) ∧ (a:Int)<(t.2.1:Int) by omega)]
    simp]
  exact park_constructor_cells geo

theorem source_parking_space {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (t:Ticket)
    (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2) :
    let S:=layoutSlice L t
    let D:=(sliceGaps S).sum
    parkingSequenceCells t S≤4*T.vertices.length ∧
    D≤T.vertices.length ∧
    S.R+1≤T.vertices.length+1 ∧ t.2.1≤T.vertices.length := by
  let S:=layoutSlice L t
  let n:=T.vertices.length
  have m:=actual_slice_mass_bound vs va nmax L eq t tm
  change Rows.mass (Rows.stations S) S.N≤n∧S.pos S.N≤n∧S.N≤n at m
  change parkingSequenceCells t S≤4*n∧(sliceGaps S).sum≤n∧S.R+1≤n+1∧t.2.1≤n
  have ok:Rows.SliceOK S:=(layout_slice_geom vs va nmax L eq t tm).1
  have h:∀ d∈sliceGaps S,8*d<t.2.1:=layout_slice_gap_bound n L t tm non
  have rp:0<S.R:=by change 0<t.2.2.2-t.2.2.1;omega
  have geo:=(slice_parking_geometry S ok t.2.1 rp h).1
  have gs:=slice_gap_sum S ok S.R ok.finish
  have mono:=slice_pos_mono ok S.R S.N ok.finish (by omega)
  have p: (sliceGaps S).sum≤n:=by unfold sliceGaps;rw [gs];omega
  have k:=ticket_inventory_bound n _ t tm
  have pc:=parking_sequence_cells_exact t S geo
  exact ⟨by omega,p,by have:=ok.finish;omega,k⟩

#print axioms actual_slice_mass_bound
#print axioms row_tape_cells_exact
#print axioms block_tape_cells_bound
#print axioms source_row_tape_space
#print axioms ticket_inventory_bound
#print axioms parking_sequence_cells_exact
#print axioms source_parking_space
end P2775Temporal.AFBridge