import AFInitialCostBound
namespace P2775Temporal.AFBridge

-- Every real prior side point is at least the local origin. The old
-- source theorem only needed [-2000,2000]; nonnegativity is essential for
-- never crossing the negative signed-word boundary.
theorem slice_side_nonneg {s : Rows.Slice} (a:Rows.SliceOK s) (i : Nat) (hi:i<s.N) :
    ∀ v∈Rows.sideOf s i,(s.pos 0:Int)≤v := by
  intro v m
  obtain ⟨j,jm,rfl⟩:=List.mem_map.mp m
  have jm0:j<s.J i:=by obtain ⟨k,km,eq⟩:=List.mem_range'.mp jm;simp at eq;omega
  have b:=a.bounds i hi j jm0
  have p:=slice_pos_mono a 0 i (by omega) (by omega)
  omega

theorem slice_past_nonneg {s : Rows.Slice} (a:Rows.SliceOK s) (i : Nat) (hi:i≤s.N) :
    ∀ v∈Rows.past (Rows.stations s) i,(s.pos 0:Int)≤v := by
  induction i with
  | zero=>simp [Rows.past]
  | succ i ih=>
    intro v m
    rw [Rows.past] at m
    rcases List.mem_merge.mp m with ml|mr
    · exact ih (by omega) v ml
    · exact slice_side_nonneg a i (by omega) v mr

theorem slice_past_length (s : Rows.Slice) (i : Nat) :
    (Rows.past (Rows.stations s) i).length=Rows.sideCount s i := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [Rows.past,Rows.join_size,ih,Rows.sideCount];simp [Rows.stations,Rows.sideOf]

theorem slice_centre_bounds {s : Rows.Slice} (a:Rows.SliceOK s) (i : Nat) (hi:i<s.N) :
    ∀ v∈Rows.centresOf s i,0≤v-(s.pos 0:Int) ∧ v-(s.pos 0:Int)≤1000 := by
  intro v vm
  obtain ⟨j,jm,rfl⟩:=List.mem_map.mp vm
  obtain ⟨k,km,e⟩:=List.mem_range'.mp (List.mem_filter.mp jm).1
  have aa:=slice_pos_mono a 0 i (by omega) (by omega)
  have ab:=a.increasing i hi
  have ac:=a.positions (i+1) (by omega)
  simp at e
  omega

theorem int_sum_constant_le (xs : List Int) (lo hi : Int) (cap:∀ x∈xs,lo≤x ∧ x≤hi) :
    lo*xs.length≤xs.sum ∧ xs.sum≤hi*xs.length := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have q:=cap x (by simp)
    have b:=ih (fun t m=>cap t (by simp [m]))
    simp only [List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one,List.sum_cons]
    omega


theorem source_F_range {s : Rows.Slice} (a:Rows.SliceOK s) (i : Nat) (hi:i≤s.N) :
    0≤Rows.F (Rows.stations s) (s.pos 0) i ∧
      Rows.F (Rows.stations s) (s.pos 0) i≤1000*((s.pos i:Int)-s.pos 0) := by
  induction i with
  | zero=>simp [Rows.F]
  | succ i ih=>
    have h:=ih (by omega)
    have inc:=a.increasing i hi
    let vs:=Rows.centresOf s i
    have all:∀ v∈vs,(s.pos 0:Int)≤v ∧ v≤(s.pos 0:Int)+1000 := by
      intro v vm
      have e:=slice_centre_bounds a i hi v vm
      omega
    have b:=int_sum_constant_le vs (s.pos 0) ((s.pos 0:Int)+1000) all
    have vc:vs.length≤s.pos (i+1)-s.pos i := by
      unfold vs Rows.centresOf
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    rw [Int.add_mul] at b
    change 0≤Rows.F (Rows.stations s) (s.pos 0) i+(vs.sum-(s.pos 0:Int)*vs.length) ∧
      Rows.F (Rows.stations s) (s.pos 0) i+(vs.sum-(s.pos 0:Int)*vs.length)≤1000*((s.pos (i+1):Int)-s.pos 0)
    omega

theorem pref_index_range (vs : List Int) (o : Int) (q : Nat) (ql:q≤vs.length)
    (cap:∀ v∈vs,0≤v-o ∧ v-o≤2000) :
    0≤Rows.pref vs o q ∧ Rows.pref vs o q≤2000*q := by
  induction q with
  | zero=>simp [Rows.pref]
  | succ q ih=>
    have h:=ih (by omega)
    have qp:q<vs.length:=by omega
    have e:=cap vs[q] (List.getElem_mem qp)
    rw [Rows.pref]
    have rd:Rows.item vs q=vs[q]:=by simp [Rows.item,List.getElem?_eq_getElem qp]
    rw [rd]
    omega

theorem source_row_G_range {s : Rows.Slice} (a:Rows.SliceOK s) (i : Nat) (hi:i≤s.R)
    (u : Int) (virt : Bool) (good:Rows.Good (Rows.row (Rows.make s) i u virt))
    (m : Int) (ml:0≤m) (mh:m≤((Rows.req (Rows.row (Rows.make s) i u virt)).g:Int)) :
    0≤(Rows.req (Rows.row (Rows.make s) i u virt)).G m ∧
      (Rows.req (Rows.row (Rows.make s) i u virt)).G m≤2000*Rows.sideCount s i := by
  let r:=Rows.row (Rows.make s) i u virt
  let vs:=Rows.past (Rows.stations s) i
  have e:∀ v∈vs,0≤v-(s.pos 0:Int) ∧ v-(s.pos 0:Int)≤2000 := by
    intro v vm
    have lo:=slice_past_nonneg a i (by have:=a.finish;omega) v vm
    have il:i≤(Rows.make s).N:=by change i≤s.N;have:=a.finish;omega
    have h:=Rows.past_ok (Rows.local_of_slice a) i il
    have b:=h.range v vm
    change -2000≤v-(s.pos 0:Int) ∧ v-(s.pos 0:Int)≤2000 at b
    omega
  have bm:m.toNat≤vs.length:=by
    change m≤(vs.length:Int) at mh
    omega
  have pr:=pref_index_range vs (s.pos 0) m.toNat bm e
  have ep:((Rows.req r).G (m.toNat:Int))=Rows.pref vs (s.pos 0) m.toNat := (Rows.represents good).1 m.toNat bm
  rw [Int.toNat_of_nonneg ml] at ep
  rw [ep]
  have len:=slice_past_length s i
  change vs.length=Rows.sideCount s i at len
  omega

#print axioms slice_side_nonneg
#print axioms slice_past_nonneg
#print axioms slice_past_length
#print axioms slice_centre_bounds
#print axioms int_sum_constant_le
#print axioms source_F_range
#print axioms pref_index_range
#print axioms source_row_G_range

theorem park_sequence_index_lower {k D final : Nat} {ps : List Nat}
    (h:ParkingGeometry k D final ps) (a : Int) (ha:2≤a) (j : Nat)
    (jm:j<(makeParkSequence k D final ps a).length) :
    (j:Int)≤((makeParkSequence k D final ps a)[j]?).getD 0 := by
  have ak:a<(k:Int) := by
    by_cases b:a<(k:Int)
    · exact b
    · simp [makeParkSequence,ha,b] at jm
  let L:=(parkRow k D final ps a.toNat).length
  have len:(makeParkSequence k D final ps a).length=L := by simp [makeParkSequence,ha,ak,L]
  have g:=park_row_length_exact h a ha
  change 0<L ∧ AFParkGreedy.g (parkStations h) k a (L-1)=(final:Int) ∧
    (∀ j<L-1,AFParkGreedy.g (parkStations h) k a j<(final:Int)) ∧ _ at g
  have all (j : Nat) (jl:j<L) : (j:Int)≤AFParkGreedy.g (parkStations h) k a j := by
    induction j with
    | zero=>exact (AFParkGreedy.g_bound _ _ _ _).1
    | succ j ih=>
      have prev:=ih (by omega)
      have b:=g.2.2.1 j (by omega)
      have c:=AFParkGreedy.g_strict_until_last (parkStations h) k a (park_geom_gap h) j b
      omega
  rw [make_park_sequence_exact h a ha j jm]
  exact all j (by omega)

theorem slice_option_count_bound (s : Rows.Slice) (t : Ticket) (a:Rows.SliceOK s)
    (rp:0<s.R) (light:∀ d∈sliceGaps s,8*d<t.2.1)
    (r : Bridge.Req) (ha:2≤stock) (dpos:1≤r.d)
    (q : Nat) (p:Bridge.Permitted (sliceParking t s) r stock q) :
    (q:Int)≤r.d+1 := by
  by_cases z:q≤1
  · omega
  · have h:=slice_parking_geometry s a t.2.1 rp light
    let gs:=sliceGaps s
    let ps:=stationsFrom 0 gs
    let final:=ps.getLast?.getD 0
    change ParkingGeometry t.2.1 gs.sum final ps ∧ _ at h
    have ok:=p.2.2.2 q p.1 (by omega)
    unfold Bridge.allowed at ok
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have b:((sliceParking t s).seq stock)[q-2]?.getD 0<(sliceParking t s).last (r.d-1) := by
      rcases ok.2 with c|c
      · contradiction
      · exact c
    have len:q-2<(makeParkSequence t.2.1 gs.sum final ps stock).length := by
      have e:=ok.1
      change q≤(makeParkSequence t.2.1 gs.sum final ps stock).length at e
      omega
    have e:=park_sequence_index_lower h.1 stock ha (q-2) len
    have last:=make_parking_last_bound t.2.1 gs.sum final ps (cutsFrom 0 gs) (r.d-1) (by omega)
    change ((makeParkSequence t.2.1 gs.sum final ps stock)[q-2]?).getD 0<
      (makeParking t.2.1 gs.sum final ps (cutsFrom 0 gs)).last (r.d-1) at b
    omega

theorem actual_row_from_call {s : Rows.Slice} (base : Bridge.Batch) (rs : List Rows.Row)
    (rm:rs∈Rows.calls (Rows.make s) base) (q : Nat) (hq:q<rs.length) :
    ∃ i u v,rs[q]=Rows.row (Rows.make s) i u v := by
  unfold Rows.calls Rows.batches at rm
  rcases List.mem_append.mp rm with ab|vc
  · rcases List.mem_append.mp ab with tc|lc
    · simp at tc
      subst rs
      obtain ⟨u,um,eq⟩:=List.mem_map.mp (List.getElem_mem hq)
      exact ⟨s.R,u,false,eq.symm⟩
    · obtain ⟨u,um,rfl⟩:=List.mem_map.mp lc
      obtain ⟨i,im,eq⟩:=List.mem_map.mp (List.getElem_mem hq)
      exact ⟨i,u,false,eq.symm⟩
  · obtain ⟨c,cm,rfl⟩:=List.mem_map.mp vc
    obtain ⟨i,im,eq⟩:=List.mem_flatMap.mp (List.getElem_mem hq)
    obtain ⟨u,um,e⟩:=List.mem_map.mp eq
    exact ⟨i,32+(u:Int),true,e.symm⟩

def slicePrefixMass (s : Rows.Slice) (i : Nat) :=
  s.pos i-s.pos 0+Rows.sideCount s i

#print axioms park_sequence_index_lower
#print axioms slice_option_count_bound
#print axioms actual_row_from_call


theorem write_fee_prefix (s : Rows.Slice) (a:Rows.SliceOK s) (T : Ticket)
    (rp:0<s.R) (light:∀ d∈sliceGaps s,8*d<T.2.1)
    (base : Bridge.Batch) (park:base.park=sliceParking T s)
    (rs : List Rows.Row) (rm:rs∈Rows.calls (Rows.make s) base)
    (cols:Rows.Columns base) (kcap:base.park.k≤1000)
    (ac:∀ j<base.m,2≤(base.f j).a)
    (capacity:∀ i,1≤i→i≤s.R→s.holes i≤1000)
    (w : Bridge.Write) (wm:w∈Bridge.writes (Rows.assemble base rs)) :
    let r:=(Rows.assemble base rs).ask w.src.1
    let x:=base.f w.src.2
    x.c≤w.state.c ∧ w.state.c≤x.c+4000*(slicePrefixMass s r.i:Int) := by
  let batch:=Rows.assemble base rs
  have ar:Bridge.Arrays batch:=(Rows.slice_arrays a cols rm).1
  obtain ⟨i,j,mem,fit,t,perm,eq⟩:=Bridge.write_iff.mp wm
  have ix:=Bridge.callback_filter (Bridge.from_arrays ar) mem
  have qr: i<rs.length:=ix.1
  have bounds:=row_request_bounds base a rp rs rm i qr
  have qe:batch.ask i=Rows.req rs[i] := Rows.ask_eq base qr
  have fam:Rows.Family rs := (Rows.families (Rows.local_of_slice a) _ _).2 rs rm
  have good:=fam.good rs[i] (List.getElem_mem qr)
  obtain ⟨ni,u,vir,geom⟩:=actual_row_from_call base rs rm i qr
  rw [geom] at good qe
  change 0<(batch.ask i).i ∧ (batch.ask i).i≤s.R ∧ _ at bounds
  rw [qe] at bounds
  change 0<ni ∧ ni≤s.R ∧ 1≤((s.pos ni:Int)-s.pos 0) ∧
    (s.holes ni=s.holes ni) ∧ s.tasks ni=s.tasks ni at bounds
  have gF:=source_F_range a ni (by have:=a.finish;omega)
  have port: (batch.ask i).i=ni := by rw [qe];rfl
  have d: (batch.ask i).d=(s.pos ni:Int)-s.pos 0 := by rw [qe];rfl
  have hf:(batch.ask i).F=Rows.F (Rows.stations s) (s.pos 0) ni := by rw [qe];rfl
  have hc: (batch.ask i).holes=s.holes ni := by rw [qe];rfl
  have fit' := fit.1
  unfold Bridge.valid at fit'
  have pr:=source_row_G_range a ni bounds.2.1 u vir good
    (Bridge.amount (batch.ask i) (batch.f j) (Bridge.back (batch.ask i) (batch.f j)))
    (by exact fit'.1) (by rw [←qe];exact fit'.2)
  rw [←qe] at pr
  have pk:batch.park=sliceParking T s:=park
  have permission:Bridge.Permitted (sliceParking T s) (batch.ask i) (batch.f j).a t:=by rwa [←pk]
  have pcount:=slice_option_count_bound s T a rp light (batch.ask i) (ac j ix.2.1) (by rw [d];exact bounds.2.2.1) t permission
  rw [←eq]
  change (batch.f j).c≤Bridge.realCost (batch.ask i) (batch.f j)+4*t ∧
    Bridge.realCost (batch.ask i) (batch.f j)+4*t≤(batch.f j).c+4000*(slicePrefixMass s (batch.ask i).i:Int)
  have debt:(batch.ask i).u-Bridge.back (batch.ask i) (batch.f j)≤1000 := by
    have e:=fit.2.1
    rw [hc] at e
    exact Int.le_trans e (capacity ni bounds.1 bounds.2.1)
  have d0:0≤(batch.ask i).d:=by rw [d];omega
  have stock0:0≤batch.park.k:=by rw [pk];change 0≤(T.2.1:Int);omega
  have stockCap:batch.park.k≤1000 := kcap
  have b0:0≤(batch.ask i).u-Bridge.back (batch.ask i) (batch.f j) := by
    have e:=Bridge.positive ((Bridge.from_arrays ar).cells i j ix.1 ix.2.1)
    omega
  have mul0:0≤(batch.ask i).d*(batch.park.k+((batch.ask i).u-Bridge.back (batch.ask i) (batch.f j))) :=
    Int.mul_nonneg d0 (by omega)
  have mulcap:(batch.ask i).d*(batch.park.k+((batch.ask i).u-Bridge.back (batch.ask i) (batch.f j)))≤(batch.ask i).d*2000 :=
    Int.mul_le_mul_of_nonneg_left (by omega) d0
  have eqd:(slicePrefixMass s ni:Int)=(batch.ask i).d+Rows.sideCount s ni := by
    unfold slicePrefixMass
    rw [d]
    have p:=slice_pos_mono a 0 ni (by omega) (by have:=a.finish;omega)
    omega
  unfold Bridge.realCost
  rw [ar.fixed j ix.2.1,port,eqd,hf]
  rw [d] at mulcap mul0 pcount ⊢
  omega

#print axioms write_fee_prefix

end P2775Temporal.AFBridge