import AFPricePhysical
namespace AFSourceParking
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw)
open AFParkGreedy AFParkCoords AFPricePhysical
open AFUnit (allRows)

-- Unit start positions in the concrete concatenated raw rows. These
-- are precisely AF.cpp's cuts array minus the end sentinel.
def cutsAt (i:Int):List AFUnit.Unit→List Int
  | []=>[]
  | u::us=>i::cutsAt (i+u.rows.length) us

theorem stationCoords_append (i:Int) (xs ys:List (Layer×Pick)):
    stationCoords i (xs++ys)=stationCoords i xs++stationCoords (i+xs.length) ys := by
  induction xs generalizing i with
  | nil=>simp [stationCoords]
  | cons q xs ih=>
    obtain ⟨r,p⟩:=q
    have he:(i+1)+(xs.length:Int)=i+((r,p)::xs).length:=by simp;omega
    simp only [List.cons_append,stationCoords]
    rw [ih,he]
    by_cases h:1≤r.canStop <;> simp [h]

theorem no_station_corridor (i:Int) (qs:List Raw) (h:∀ q∈qs,q.r.canStop=0):
    stationCoords i (rawPairs qs)=[] := by
  induction qs generalizing i with
  | nil=>rfl
  | cons q qs ih=>
    have hq:=h q (by simp)
    have ht:=ih (i+1) (fun q hq=>h q (by simp [hq]))
    change stationCoords i ((q.r,q.p)::rawPairs qs)=[]
    simp [stationCoords,hq,ht]

theorem one_unit_station (i:Int) (u:AFUnit.Unit) (h:u.real):
    stationCoords i (rawPairs u.rows)=[i] := by
  have ht:=no_station_corridor (i+1) u.corridor (fun q hq=>(h.2.2 q hq).1)
  change stationCoords i ((u.station.r,u.station.p)::rawPairs u.corridor)=[i]
  simp [stationCoords,h.1,ht]

theorem cuts_station_exact (i:Int) (us:List AFUnit.Unit) (h:∀ u∈us,u.real):
    stationCoords i (rawPairs (allRows us))=cutsAt i us := by
  induction us generalizing i with
  | nil=>rfl
  | cons u us ih=>
    have hu:=one_unit_station i u (h u (by simp))
    have htail:=ih (i+u.rows.length) (fun q hq=>h q (by simp [hq]))
    change stationCoords i (rawPairs (u.rows++allRows us))=i::cutsAt (i+u.rows.length) us
    simp only [rawPairs,List.map_append,stationCoords_append,List.length_map]
    change stationCoords i (rawPairs u.rows)++stationCoords (i+u.rows.length) (rawPairs (allRows us))=_
    rw [hu,htail]
    rfl

theorem cuts_bounds (i:Int) (us:List AFUnit.Unit) (p:Int) (hm:p∈cutsAt i us):
    i≤p∧p<i+(allRows us).length := by
  induction us generalizing i with
  | nil=>simp [cutsAt] at hm
  | cons u us ih=>
    rcases List.mem_cons.mp hm with rfl|hm
    · have hlen:0<u.rows.length:=by simp [AFUnit.Unit.rows]
      change p≤p∧p<p+(u.rows++allRows us).length
      simp;omega
    · have hh:=ih (i+u.rows.length) hm
      change i≤p∧p<i+(u.rows++allRows us).length
      simp;omega

theorem cuts_nonempty (i:Int) (us:List AFUnit.Unit) (h:us≠[]):i∈cutsAt i us := by
  cases us
  · contradiction
  · simp [cutsAt]

-- Every unit in the high fixed-inventory block has length < k/8 because
-- its own threshold includes its w. Thus k>=4 and one can advance to
-- next station with an availability reset k-2.
theorem high_unit_gap (u:AFUnit.Unit) (k:Int) (S:Nat) (hw:u.w≤S)
    (high:8*(1+(S:Int))<k): (u.rows.length:Int)≤k-3 := by
  have hlen:u.rows.length≤u.w:=by simp [AFUnit.Unit.w]
  omega

theorem cuts_gap_successor (i:Int) (us:List AFUnit.Unit) (k p:Int)
    (hgap:∀ u∈us,(u.rows.length:Int)≤k-3)
    (hm:p∈cutsAt i us) (hmore:∃ q∈cutsAt i us,p<q):
    ∃ q∈cutsAt i us,p<q∧q≤p+k-3 := by
  induction us generalizing i with
  | nil=>simp [cutsAt] at hm
  | cons u us ih=>
    have hlen:0<u.rows.length:=by simp [AFUnit.Unit.rows]
    have hgu:=hgap u (by simp)
    obtain ⟨q,hq,hpq⟩:=hmore
    rcases List.mem_cons.mp hm with he|hm
    · subst p
      have ht:us≠[]:=by
        intro he
        rw [he] at hq
        simp [cutsAt] at hq
        omega
      exact ⟨i+u.rows.length,List.mem_cons.mpr (.inr (cuts_nonempty _ _ ht)),by omega,by omega⟩
    · have hb:=cuts_bounds (i+u.rows.length) us p hm
      have hql:q∈cutsAt (i+u.rows.length) us:=by
        rcases List.mem_cons.mp hq with h0|hq
        · omega
        · exact hq
      obtain ⟨z,hz,hp,hcap⟩:=ih (i+u.rows.length) (fun x hx=>hgap x (by simp [hx])) hm ⟨q,hql,hpq⟩
      exact ⟨z,List.mem_cons.mpr (.inr hz),hp,hcap⟩

def stationSet (us:List AFUnit.Unit) (h:us≠[]):Stations := by
  let P:=cutsAt 0 us
  let D:Int:=(allRows us).length
  have h0:0∈P:=cuts_nonempty 0 us h
  let e:=furthest P D
  refine ⟨P,e,h0,furthest_mem P D h0,?_⟩
  intro p hp
  have hh:=cuts_bounds 0 us p hp
  exact ⟨hh.1,furthest_max P D p hp (by dsimp [D];omega)⟩

theorem stationSet_exact (us:List AFUnit.Unit) (hne:us≠[]) (h:∀ u∈us,u.real):
    (stationSet us hne).pos=stationCoords 0 (rawPairs (allRows us)) :=
  (cuts_station_exact 0 us h).symm

theorem stationSet_gap (us:List AFUnit.Unit) (hne:us≠[]) (k:Int)
    (hgap:∀ u∈us,(u.rows.length:Int)≤k-3):noBigGap (stationSet us hne) k := by
  intro p hm hp
  change p∈cutsAt 0 us at hm
  have hlast:((stationSet us hne).last)∈cutsAt 0 us:=(stationSet us hne).last_mem
  exact cuts_gap_successor 0 us k p hgap hm ⟨_,hlast,hp⟩

theorem cuts_append (i:Int) (us vs:List AFUnit.Unit):
    cutsAt i (us++vs)=cutsAt i us++cutsAt (i+(allRows us).length) vs := by
  induction us generalizing i with
  | nil=>simp [cutsAt,allRows]
  | cons u us ih=>
    change i::cutsAt (i+u.rows.length) (us++vs)=i::(cutsAt (i+u.rows.length) us++cutsAt (i+(u.rows++allRows us).length) vs)
    rw [ih]
    rw [show i+(u.rows.length:Int)+(allRows us).length=i+(u.rows++allRows us).length by simp;omega]

theorem stationSet_prefix (us vs:List AFUnit.Unit) (hne:us≠[]):
    IsPrefix (stationSet us hne) (stationSet (us++vs) (by
      intro h;have hlen:=congrArg List.length h;simp at hlen;exact hne hlen.1)) := by
  let S:=stationSet us hne
  let G:=stationSet (us++vs) (by
    intro h;have hlen:=congrArg List.length h;simp at hlen;exact hne hlen.1)
  have hlast:S.last∈cutsAt 0 us:=S.last_mem
  have hend:S.last<(allRows us).length:=by
    simpa using (cuts_bounds 0 us S.last hlast).2
  change IsPrefix S G
  refine ⟨?_,?_⟩
  · change S.last∈cutsAt 0 (us++vs)
    rw [cuts_append]
    exact List.mem_append.mpr (.inl hlast)
  · intro p
    change p∈cutsAt 0 us↔p∈cutsAt 0 (us++vs)∧p≤S.last
    rw [cuts_append]
    constructor
    · intro hp
      exact ⟨List.mem_append.mpr (.inl hp),(S.bounds p hp).2⟩
    · rintro ⟨hp,hcap⟩
      rcases List.mem_append.mp hp with hp|hp
      · exact hp
      · have hh:=(cuts_bounds (0+(allRows us).length) vs p hp).1
        omega

theorem final_station_gap (i:Int) (us:List AFUnit.Unit) (hne:us≠[]) (k:Int)
    (hgap:∀ u∈us,(u.rows.length:Int)≤k-3):
    ∃ p∈cutsAt i us,i+(allRows us).length≤p+k-3 := by
  induction us generalizing i with
  | nil=>contradiction
  | cons u us ih=>
    have hu:=hgap u (by simp)
    by_cases h:us=[]
    · subst us
      refine ⟨i,by simp [cutsAt],?_⟩
      change i+(u.rows++[]).length≤i+k-3
      simp;omega
    · obtain ⟨p,hp,hbound⟩:=ih (i+u.rows.length) h (fun x hx=>hgap x (by simp [hx]))
      refine ⟨p,List.mem_cons.mpr (.inr hp),?_⟩
      change i+(u.rows++allRows us).length≤p+k-3
      simp;omega

theorem stationSet_exit_gap (us:List AFUnit.Unit) (hne:us≠[]) (k:Int)
    (hgap:∀ u∈us,(u.rows.length:Int)≤k-3):
    ((allRows us).length:Int)≤(stationSet us hne).last+k-3 := by
  obtain ⟨p,hp,hb⟩:=final_station_gap 0 us hne k hgap
  have hh:=(stationSet us hne).bounds p hp
  omega

-- AF.cpp Parking::options uses global seq[g] but truncates to last
-- station of query prefix. Both the query's q and emitted endpoint are
-- exactly those of the local geometry from actual source units.
theorem source_truncation (us vs:List AFUnit.Unit) (hne:us≠[]) (k a:Int)
    (hk:4≤k) (ha:2≤a) (hgap:∀ u∈us,(u.rows.length:Int)≤k-3)
    (j:Nat):
    let S:=stationSet us hne
    let G:=stationSet (us++vs) (by
      intro h;have hlen:=congrArg List.length h;simp at hlen;exact hne hlen.1)
    (g S k a j=min S.last (g G k a j))∧
      (((allRows us).length:Int)≤reach S k a j↔((allRows us).length:Int)≤reach G k a j) := by
  dsimp only
  have hprefix:=stationSet_prefix us vs hne
  have hexit:=stationSet_exit_gap us hne k hgap
  exact ⟨prefix_g _ _ hprefix k a (by omega) ha j,
    prefix_reach_iff _ _ hprefix k a _ (by omega) ha (by omega) j⟩

-- Strict progress by at least one before the last station guarantees a
-- finite precomputed sequence. This also characterizes exact C++ stopping.
theorem hits_last (S:Stations) (k a:Int) (hgap:noBigGap S k):
    ∃ j≤S.last.toNat,g S k a j=S.last := by
  have hn:0≤S.last:=(S.bounds _ S.last_mem).1
  let n:=S.last.toNat
  have hcast:(n:Int)=S.last:=by dsimp [n];omega
  classical
  by_cases he:∃ j≤n,g S k a j=S.last
  · exact he
  · have hinc:∀ j≤n,(j:Int)≤g S k a j:=by
      intro j hj
      induction j with
      | zero=>exact (g_bound S k a 0).1
      | succ j ih=>
        have ih':(j:Int)≤g S k a j:=ih (by omega)
        have hle:=(g_bound S k a j).2
        have hneq:g S k a j≠S.last:=fun heq=>he ⟨j,by omega,heq⟩
        have hlt:g S k a j<S.last:=by omega
        have hprog:=g_strict_until_last S k a hgap j hlt
        omega
    have hh:=hinc n (by omega)
    have hb:=(g_bound S k a n).2
    exact False.elim (he ⟨n,by omega,by omega⟩)

theorem finite_sequence_length (S:Stations) (k a:Int) (hk:3≤k) (hgap:noBigGap S k):
    ∃ m, g S k a m=S.last∧(∀ j<m,g S k a j<S.last)∧
      ∀ r,realCount S k a r↔r≤m+1 := by
  obtain ⟨n,hn,he⟩:=hits_last S k a hgap
  obtain ⟨m,hm,hend,hmin⟩:=least_exists_below (fun j=>g S k a j=S.last) n he
  have hstrict:∀ j<m,g S k a j<S.last:=by
    intro j hj
    have hle:=(g_bound S k a j).2
    have hh:=hmin j hj
    omega
  refine ⟨m,hend,hstrict,?_⟩
  intro r
  cases r with
  | zero=>simp [realCount]
  | succ r=>
    cases r with
    | zero=>simp [realCount]
    | succ j=>
      change g S k a j<S.last↔j+2≤m+1
      constructor
      · intro hh
        by_cases hj:j<m
        · omega
        · have hmono:=g_mono_count S k a hk (show m≤j by omega)
          omega
      · intro hj
        exact hstrict j (by omega)

-- When queried prefix is truncated, its real count condition is exactly
-- the C++ previous-station-at-end break. Any prefix admissible count
-- is also within the length of global precomputed seq.
theorem prefix_real_count (S G:Stations) (h:IsPrefix S G) (k a:Int)
    (hk:3≤k) (ha:2≤a) (r:Nat):
    (realCount S k a r↔
      (match r with | 0=>True | 1=>True | j+2=>g G k a j<S.last))∧
    (realCount S k a r→realCount G k a r) := by
  have hl:S.last≤G.last:=(G.bounds S.last h.1).2
  cases r with
  | zero=>simp [realCount]
  | succ r=>
    cases r with
    | zero=>simp [realCount]
    | succ j=>
      have he:=prefix_g S G h k a hk ha j
      change (g S k a j<S.last↔g G k a j<S.last) ∧ (g S k a j<S.last→g G k a j<G.last)
      omega

-- Code option availability, using the global precomputed seq and end
-- cap. The r=0 case is a-d and never accesses the sequence.
def codeAvail (S G:Stations) (k a d:Int):Nat→Int
  | 0=>a-d
  | j+1=>k-1-d+min S.last (g G k a j)

theorem codeAvail_exact (S G:Stations) (h:IsPrefix S G) (k a d:Int)
    (hk:3≤k) (ha:2≤a) (r:Nat):
    codeAvail S G k a d r=reach S k a r-d := by
  cases r with
  | zero=>rfl
  | succ j=>
    have hh:=prefix_g S G h k a hk ha j
    change k-1-d+min S.last (g G k a j)=g S k a j+k-1-d
    omega

-- An emitted real candidate has an in-bounds index in the finite
-- sequence, survives the previous-station end break, and its output
-- availability is exactly the demonstrated greedy endpoint.
def codeBreak (S G:Stations) (k a:Int) (r:Nat):Prop:=
  match r with | 0=>True | 1=>True | j+2=>g G k a j<S.last

theorem exact_code_option (S G:Stations) (h:IsPrefix S G) (k a d:Int)
    (hk:4≤k) (ha:2≤a) (hgap:noBigGap G k) (hexit:d≤S.last+k-1)
    {q r:Nat} (hq:d≤reach S k (k-1) q)
    (hmin:∀ j<q,¬d≤reach S k (k-1) j)
    (hqr:q≤r) (hr:r≤q+3) (hreal:realCount S k a r)
    (hreach:d≤reach S k a r):
    ∃ m,g G k a m=G.last ∧ (∀ j<m,g G k a j<G.last) ∧
      r≤m+1 ∧
      codeBreak S G k a r∧
      d≤reach G k (k-1) q ∧ (∀ j<q,¬d≤reach G k (k-1) j) ∧
      0≤codeAvail S G k a d r ∧ codeAvail S G k a d r=reach S k a r-d := by
  obtain ⟨m,hm,hbefore,hlen⟩:=finite_sequence_length G k a (by omega) hgap
  have hrc:=prefix_real_count S G h k a (by omega) ha r
  have hrealG:=hrc.2 hreal
  have hidx: r≤m+1:=(hlen r).mp hrealG
  have hbreak:codeBreak S G k a r:=hrc.1.mp hreal
  have hqG: d≤reach G k (k-1) q:=
    (prefix_reach_iff S G h k (k-1) d (by omega) (by omega) hexit q).mp hq
  have hminG:∀ j<q,¬d≤reach G k (k-1) j:=by
    intro j hj hq'
    exact hmin j hj ((prefix_reach_iff S G h k (k-1) d (by omega) (by omega) hexit j).mpr hq')
  have he:=codeAvail_exact S G h k a d (by omega) ha r
  exact ⟨m,hm,hbefore,hidx,hbreak,hqG,hminG,by omega,he⟩

-- The one moving need pointer in AF.cpp never needs to go backward:
-- minimum feasible count for consecutive increasing query coordinates.
theorem need_nondecreasing (G:Stations) (k a d₁ d₂:Int) (hle:d₁≤d₂)
    (q₁ q₂:Nat) (hq₂:d₂≤reach G k a q₂)
    (hmin₁:∀ j<q₁,¬d₁≤reach G k a j):
    q₁≤q₂ := by
  by_cases he:q₁≤q₂
  · exact he
  · exact False.elim (hmin₁ q₂ (by omega) (by omega))

end AFSourceParking
#print axioms AFSourceParking.stationCoords_append
#print axioms AFSourceParking.no_station_corridor
#print axioms AFSourceParking.one_unit_station
#print axioms AFSourceParking.cuts_station_exact
#print axioms AFSourceParking.cuts_bounds
#print axioms AFSourceParking.cuts_nonempty
#print axioms AFSourceParking.high_unit_gap
#print axioms AFSourceParking.cuts_gap_successor
#print axioms AFSourceParking.stationSet_exact
#print axioms AFSourceParking.stationSet_gap

#print axioms AFSourceParking.cuts_append
#print axioms AFSourceParking.stationSet_prefix
#print axioms AFSourceParking.final_station_gap
#print axioms AFSourceParking.stationSet_exit_gap
#print axioms AFSourceParking.source_truncation
#print axioms AFSourceParking.hits_last
#print axioms AFSourceParking.finite_sequence_length
#print axioms AFSourceParking.prefix_real_count
#print axioms AFSourceParking.codeAvail_exact
#print axioms AFSourceParking.exact_code_option
#print axioms AFSourceParking.need_nondecreasing
