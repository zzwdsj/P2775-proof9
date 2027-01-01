import AFSourceRowMatch
namespace P2775Temporal.AFBridge
open Scan
open AFZeroSmall (LayerUnit layerRows)
open AFParkGreedy

theorem source_gaps_rows (us:List LayerUnit) (term:Layer) (R:Nat) (hr:R≤us.length) :
    sliceGaps (sourceSlice us term R)=(us.take R).map (fun u=>u.rows.length) := by
  apply List.ext_getElem
  · simp [sliceGaps,sourceSlice,Nat.min_eq_left hr]
  · intro i ih jh
    have il:i<R:=by simpa [sliceGaps,sourceSlice] using ih
    have iu:i<us.length:=by omega
    simp only [sliceGaps,List.getElem_map,List.getElem_range,List.getElem_take,sourceSlice]
    rw [source_pos_step us i iu]
    omega

theorem stations_from_append (p:Nat) (xs ys:List Nat) :
    stationsFrom p (xs++ys)=stationsFrom p xs++stationsFrom (p+xs.sum) ys := by
  induction xs generalizing p with
  | nil=>simp [stationsFrom]
  | cons x xs ih=>simp [stationsFrom,ih,Nat.add_assoc]

theorem stations_from_min (p:Nat) (xs:List Nat) : ∀ q∈stationsFrom p xs,p≤q := by
  induction xs generalizing p with
  | nil=>simp [stationsFrom]
  | cons x xs ih=>
    intro q qm
    rw [stationsFrom] at qm
    rcases List.mem_cons.mp qm with rfl|m
    · omega
    · have e:=ih (p+x) q m
      omega

theorem stations_coords (us:List LayerUnit) (p:Nat) :
    (stationsFrom p (us.map fun u=>u.rows.length)).map (fun x:Nat=>(x:Int))=
      AFHighDispatch.unitCoords p us := by
  induction us generalizing p with
  | nil=>rfl
  | cons u us ih=>simp [stationsFrom,AFHighDispatch.unitCoords,ih,Int.natCast_add]

theorem slice_prefix_gaps (us:List LayerUnit) (term:Layer) (R i:Nat) (hr:R≤us.length) (hi:i≤R) :
    (sliceGaps (sourceSlice us term R)).take i=sliceGaps (sourceSlice us term i) := by
  rw [source_gaps_rows us term R hr,source_gaps_rows us term i (by omega),←List.map_take,List.take_take]
  simp [Nat.min_eq_left hi]

theorem slice_prefix_ok (us:List LayerUnit) (term:Layer) (R i:Nat)
    (h:Rows.SliceOK (sourceSlice us term R)) (hi:i≤R) : Rows.SliceOK (sourceSlice us term i) :=
  by
    refine ⟨by have:=h.finish;change R≤us.length at this;change i≤us.length;omega,
      h.positions,h.increasing,?_,h.bounds,h.depths⟩
    have e:=h.span
    change sourcePos us us.length-sourcePos us 0+Rows.sideCount (sourceSlice us term R) us.length≤1000 at e
    change sourcePos us us.length-sourcePos us 0+Rows.sideCount (sourceSlice us term i) us.length≤1000
    rw [source_side_count us term R us.length (by omega)] at e
    rw [source_side_count us term i us.length (by omega)]
    exact e

theorem geometry_prefix {k D fin : Nat} {ps : List Nat} (geo:ParkingGeometry k D fin ps)
    {D' fin' : Nat} {ps' : List Nat} (loc:ParkingGeometry k D' fin' ps')
    (zs:List Nat) (eq:ps=ps'++stationsFrom D' zs) :
    AFParkGreedy.IsPrefix (parkStations loc) (parkStations geo) := by
  unfold AFParkGreedy.IsPrefix
  have m:fin'∈ps:=by rw [eq];exact List.mem_append_left _ loc.last
  refine ⟨List.mem_map.mpr ⟨fin',m,rfl⟩,?_⟩
  intro p
  constructor
  · intro pm
    obtain ⟨q,qm,rfl⟩:=List.mem_map.mp pm
    exact ⟨List.mem_map.mpr ⟨q,by rw [eq];exact List.mem_append_left _ qm,rfl⟩,by change (q:Int)≤(fin':Int);have:=loc.cap q qm;omega⟩
  · rintro ⟨pm,le⟩
    obtain ⟨q,qm,rfl⟩:=List.mem_map.mp pm
    rw [eq] at qm
    rcases List.mem_append.mp qm with a|b
    · exact List.mem_map.mpr ⟨q,a,rfl⟩
    · have lb:=stations_from_min D' zs q b
      have bd:=loc.finalD
      change (q:Int)≤(fin':Int) at le
      omega

theorem geometry_local_last {k D fin : Nat} {ps : List Nat} (geo:ParkingGeometry k D fin ps)
    {D' fin' : Nat} {ps' : List Nat} (loc:ParkingGeometry k D' fin' ps')
    (zs:List Nat) (eq:ps=ps'++stationsFrom D' zs) :
    AFParkGreedy.furthest (parkStations geo).pos ((D':Int)-1)=(fin':Int) := by
  have p:=geometry_prefix geo loc zs eq
  let b:=(D':Int)-1
  let w:=AFParkGreedy.furthest (parkStations geo).pos b
  have hb:0≤b:=by have:=loc.finalD;unfold b;omega
  have lo:(fin':Int)≤w:=furthest_max _ _ _ p.1 (by have:=loc.finalD;unfold b;omega)
  have wm:w∈(parkStations geo).pos:=furthest_mem _ b (parkStations geo).zero
  have wl:w≤b:=furthest_le (parkStations geo).pos b hb
  have hi:w≤fin':=by
    obtain ⟨q,qm,qe⟩:=List.mem_map.mp wm
    rw [eq] at qm
    rcases List.mem_append.mp qm with m|m
    · have c:=loc.cap q m
      change (q:Int)=w at qe
      omega
    · have lb:=stations_from_min D' zs q m
      change (q:Int)=w at qe
      change w≤b at wl
      unfold b at wl
      omega
  change w=(fin':Int)
  omega

theorem prefix_reach_threshold (S G:Stations) (h:IsPrefix S G) (k d a:Int)
    (hk:3≤k) (ha:2≤a) (exit:d≤S.last+k-1) (j:Nat) :
    d≤reach S k a j ↔ d≤reach G k a j := by
  cases j with
  | zero=>rfl
  | succ j=>
    rw [reach,reach,prefix_g S G h k a hk ha j]
    omega

#print axioms source_gaps_rows
#print axioms stations_from_append
#print axioms stations_from_min
#print axioms stations_coords
#print axioms slice_prefix_gaps
#print axioms slice_prefix_ok
#print axioms geometry_prefix
#print axioms geometry_local_last
#print axioms prefix_reach_threshold


noncomputable def source_exact_park (us:List LayerUnit) (term:Layer) (R i:Nat)
    (t:Ticket) (u:Int) (virt:Bool)
    (h:Rows.SliceOK (sourceSlice us term R))
    (light:∀ d∈sliceGaps (sourceSlice us term R),8*d<t.2.1)
    (ip:0<i) (hi:i≤R) (real:∀ x∈us,x.real) :
    AFParkingCover.ExactParkSource (rowPrefix us i)
      (sliceParking t (sourceSlice us term R))
      (Rows.req (Rows.row (Rows.make (sourceSlice us term R)) i u virt)) := by
  let s:=sourceSlice us term R
  let sl:=sourceSlice us term i
  let p:=sliceParking t s
  let req:=Rows.req (Rows.row (Rows.make s) i u virt)
  let gs:=sliceGaps s
  let ls:=sliceGaps sl
  let D:=gs.sum
  let d:=ls.sum
  let ps:=stationsFrom 0 gs
  let pl:=stationsFrom 0 ls
  let fin:=ps.getLast?.getD 0
  let last:=pl.getLast?.getD 0
  have hr:R≤us.length:=h.finish
  have hn:i≤us.length:=by omega
  have rp:0<s.R:=by change 0<R;omega
  have hl:=slice_prefix_ok us term R i h hi
  have ll:ls=gs.take i:=(slice_prefix_gaps us term R i hr hi).symm
  have llight:∀ x∈ls,8*x<t.2.1:=by intro x xm;rw [ll] at xm;exact light x (List.mem_of_mem_take xm)
  have geo:ParkingGeometry t.2.1 D fin ps ∧ D≤fin+t.2.1-1:=slice_parking_geometry s h t.2.1 rp light
  have loc:ParkingGeometry t.2.1 d last pl ∧ d≤last+t.2.1-1:=slice_parking_geometry sl hl t.2.1 ip llight
  let G:=parkStations geo.1
  let S:=parkStations loc.1
  have pe:ps=pl++stationsFrom d (gs.drop i) := by
    unfold ps pl d
    rw [ll]
    have e:=stations_from_append 0 (gs.take i) (gs.drop i)
    rw [List.take_append_drop,Nat.zero_add] at e
    exact e
  have pref:IsPrefix S G:=geometry_prefix geo.1 loc.1 _ pe
  have dd:d=sourcePos us i:=by
    unfold d ls
    have a:=slice_gap_sum sl hl i (by change i≤us.length;exact hn)
    change (sliceGaps sl).sum=sourcePos us i-sourcePos us 0 at a
    simpa [sourcePos,layerRows] using a
  have reqd:req.d=(d:Int) := by
    change (sourcePos us i:Int)-Rows.origin (Rows.make s)=_
    rw [source_slice_origin us term R,dd]
    simp
  have len:req.d.toNat=(rowPrefix us i).length := by
    rw [reqd,dd]
    simp [sourcePos,rowPrefix]
  have kin:p.k=(t.2.1:Int):=rfl
  have kmin:4≤p.k:=by have:=geo.1.k8;omega
  refine ⟨⟨S,G,pref,kmin,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact park_geom_gap loc.1
  · rw [len,List.take_length]
    change pl.map (fun x:Nat=>(x:Int))=AFHighDispatch.layerCoords 0 (layerRows (us.take i))
    unfold pl ls
    rw [source_gaps_rows us term i hn,stations_coords]
    symm
    exact AFHighDispatch.coords_real_units 0 _ (fun x m=>real x (List.mem_of_mem_take m))
  · have q:=make_parking_last_exact t.2.1 D fin ps (cutsFrom 0 gs) (req.d-1)
      (by rw [reqd];have:=loc.1.finalD;omega)
    change p.last (req.d-1)=_ at q
    change p.last (req.d-1)=(last:Int)
    rw [q,reqd]
    exact geometry_local_last geo.1 loc.1 _ pe
  · intro a ha j jm
    change ((makeParking t.2.1 D fin ps (cutsFrom 0 gs)).seq a)[j]?=_
    exact make_parking_sequence geo.1 (cutsFrom 0 gs) a ha j jm
  · change 0≤req.d ∧ req.d.toNat≤(rowPrefix us i).length
    exact ⟨by rw [reqd];omega,by omega⟩
  · intro q qm
    have m:q∈layerRows (us.take i):=List.mem_of_mem_take qm
    obtain ⟨ys,ym,qr⟩:=List.mem_flatten.mp m
    obtain ⟨v,vm,eq⟩:=List.mem_map.mp ym
    have vr:=real v (List.mem_of_mem_take vm)
    rw [←eq] at qr
    rcases List.mem_cons.mp qr with same|inside
    · rw [same]
      exact vr.2.1
    · exact (vr.2.2 q inside).2.1
  · intro a ha ak j
    exact make_park_sequence_length geo.1 a ha ak j
  · have n:=slice_parking_need_exact t s h rp light i hi
    have exit:req.d≤S.last+p.k-1:=by change _≤(last:Int)+p.k-1;rw [reqd];omega
    have e: req.d≤reach G p.k (p.k-1) (p.need req.i) := by
      change req.d≤reach G p.k (p.k-1) (p.need i)
      rw [reqd,dd]
      have z:=n.1
      change ((sourcePos us i-sourcePos us 0:Nat):Int)≤reach G p.k (p.k-1) (p.need i) at z
      have zero:sourcePos us 0=0:=rfl
      rw [zero,Nat.sub_zero] at z
      exact z
    exact (prefix_reach_threshold S G pref p.k req.d (p.k-1) (by omega) (by omega) exit _).mpr e
  · intro j hj bad
    have n:=slice_parking_need_exact t s h rp light i hi
    have exit:req.d≤S.last+p.k-1:=by change _≤(last:Int)+p.k-1;rw [reqd];omega
    have e: req.d≤reach G p.k (p.k-1) j :=
      (prefix_reach_threshold S G pref p.k req.d (p.k-1) (by omega) (by omega) exit j).mp bad
    apply n.2 j hj
    rw [reqd,dd] at e
    change ((sourcePos us i-sourcePos us 0:Nat):Int)≤reach G p.k (p.k-1) j
    have zero:sourcePos us 0=0:=rfl
    rw [zero,Nat.sub_zero]
    exact e

#print axioms source_exact_park


open P2775Temporal P2775Tree P2775Concrete P2775Staged

noncomputable def layout_exact_park {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (t:Ticket) (tm:t∈allTickets T.vertices.length (layoutSchedule T.vertices.length L))
    (non:t.2.2.1+1<t.2.2.2)
    (i:Nat) (ip:0<i) (hi:i≤t.2.2.2-t.2.2.1) (u:Int) (virt:Bool) :
    AFParkingCover.ExactParkSource (rowPrefix (L.units.drop t.2.2.1) i)
      (geometryFromSlice t (layoutSlice L t)).template.park
      (Rows.req (Rows.row (Rows.make (layoutSlice L t)) i u virt)) :=
  source_exact_park (L.units.drop t.2.2.1) L.terminal (t.2.2.2-t.2.2.1) i t u virt
    (layout_slice_geom vs va nmax L eq t tm).1
    (layout_slice_gap_bound T.vertices.length L t tm non) ip hi
    (fun x m=>L.unitsReal x (List.mem_of_mem_drop m))

#print axioms layout_exact_park

end P2775Temporal.AFBridge