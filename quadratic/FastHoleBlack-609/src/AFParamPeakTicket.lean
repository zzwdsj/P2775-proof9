import AFParamTotal
import AFSegmentSpace
namespace AFParamPeakTicket
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (layerRows LayerUnit)
variable {T:RootedTree}
abbrev Tick:=AFBridge.Ticket

theorem extent (C:Nat) (xs:List SchedUnit) (pos:∀ u∈xs,1≤u.w) (t:Tick)
    (tm:t∈allTickets C xs):t.2.1≤C∧t.2.2.2-t.2.2.1≤C:=by
  obtain ⟨K,km,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨b,bm,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨k,kk,rfl⟩:=List.mem_map.mp tm
  have kp:1≤K ∧ K≤C:=(scale_props C).1 K km
  have ki: k≤C:=by have z:=(inventory_in_span C K k kp.1 kp.2).mp kk;omega
  have bb:=budget_spec C K kp.2 kp.1
  have h:=schedule_partition bb.2.1 xs
  have ln:=block_length_mass K (budget C K) xs pos b bm
  refine ⟨ki,?_⟩
  change b.last-b.first≤C
  rcases h.2.2 b bm with small|w
  · omega
  · omega

theorem slice_mass (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (t:Tick)
    (tm:t∈allTickets C (layoutSchedule T.vertices.length L)) :
    let S:=layoutSlice L t
    Rows.mass (Rows.stations S) S.N≤T.vertices.length ∧ S.pos S.N≤T.vertices.length ∧ S.N≤T.vertices.length:=by
  let n:=T.vertices.length
  let us:=L.units.drop t.2.2.1
  let S:=layoutSlice L t
  have ok:Rows.SliceOK S:=AFParamHighRows.unclip_ok vs va nmax L eq C t tm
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
  have ul:(L.units).length≤n:=by
    have p:=layout_schedule_real_bounds vs va L eq
    simpa [layout_schedule_length] using p.2.2.2.1
  have nu:S.N=us.length:=rfl
  change Rows.mass (Rows.stations S) S.N≤n∧S.pos S.N≤n∧S.N≤n
  have m:us.length≤L.units.length:=(List.drop_sublist _ _).length_le
  refine ⟨by omega,by rw [pos];omega,by omega⟩

theorem tape_bound (b:Rows.Block) (N C:Nat)
    (range:b.R≤b.N) (rc:b.R≤C) (mass:Rows.mass b.f b.N≤N):
    blockTapeCells b≤(C+1)*(3*N+4):=by
  have each:∀ i∈List.range (b.R+1),rowTapeCells b i≤3*N+4:=by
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
  have x:=map_sum_mono (List.range (b.R+1)) (rowTapeCells b) (fun _=>3*N+4) each
  rw [sum_const,List.length_range] at x
  exact Nat.le_trans x (by rw [Nat.mul_comm (3*N+4) (b.R+1)]; apply Nat.mul_le_mul_right;omega)

theorem actual_tape (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (t:Tick)
    (tm:t∈allTickets C (layoutSchedule T.vertices.length L)):
    blockTapeCells (Rows.make (layoutSlice L t))≤(C+1)*(3*T.vertices.length+4):=by
  have h:=slice_mass vs va nmax L eq C t tm
  have ok:=AFParamHighRows.unclip_ok vs va nmax L eq C t tm
  have geo:=layout_schedule_real_bounds vs va L eq
  have e:=extent C _ geo.2.2.2.2.2.1 t tm
  have z:(layoutSlice L t).R≤C:=e.2
  exact tape_bound _ _ _ ok.finish z h.1

theorem actual_parking (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T s A) (C:Nat) (hc:C≤T.vertices.length)
    (t:Tick) (tm:t∈allTickets C (layoutSchedule T.vertices.length L)) (non:t.2.2.1+1<t.2.2.2):
    let S:=layoutSlice L t
    parkingSequenceCells t S≤2*C+2*T.vertices.length ∧ (sliceGaps S).sum≤T.vertices.length ∧ S.R≤C∧t.2.1≤C:=by
  let S:=layoutSlice L t
  let n:=T.vertices.length
  have m:=slice_mass vs va nmax L eq C t tm
  change Rows.mass (Rows.stations S) S.N≤n∧S.pos S.N≤n∧S.N≤n at m
  change parkingSequenceCells t S≤2*C+2*n ∧ (sliceGaps S).sum≤n ∧ S.R≤C∧t.2.1≤C
  have ok:Rows.SliceOK S:=AFParamHighRows.unclip_ok vs va nmax L eq C t tm
  have h:∀ d∈sliceGaps S,8*d<t.2.1:=AFParameterGeometry.gap_bound n C hc L t tm non
  have rp:0<S.R:=by change 0<t.2.2.2-t.2.2.1;omega
  have geo:=(slice_parking_geometry S ok t.2.1 rp h).1
  have gs:=slice_gap_sum S ok S.R ok.finish
  have mono:=slice_pos_mono ok S.R S.N ok.finish (by omega)
  have p: (sliceGaps S).sum≤n:=by unfold sliceGaps;rw [gs];omega
  have ex:=extent C _ (layout_schedule_real_bounds vs va L eq).2.2.2.2.2.1 t tm
  have pc:=parking_sequence_cells_exact t S geo
  have z:S.R≤C:=ex.2
  exact ⟨by omega,p,z,ex.1⟩
#print axioms extent
#print axioms slice_mass
#print axioms tape_bound
#print axioms actual_tape
#print axioms actual_parking
end AFParamPeakTicket

