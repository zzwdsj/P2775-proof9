import AFParkingArrays
namespace P2775Temporal.AFBridge

-- Real shared row positions supply the per-ticket gaps: no independent
-- parking-state function is permitted in the new constructor.
def sliceGaps (s : Rows.Slice) : List Nat :=
  (List.range s.R).map fun i=>s.pos (i+1)-s.pos i

def sliceParking (t : Ticket) (s : Rows.Slice) : Bridge.Parking :=
  let gaps:=sliceGaps s
  let ps:=stationsFrom 0 gaps
  makeParking t.2.1 gaps.sum (ps.getLast?.getD 0) ps (cutsFrom 0 gaps)

def dummyReq : Bridge.Req := ⟨0,0,false,0,0,0,(fun _=>0),(fun _=>0),(fun _=>0),(fun _=>0),0,0,0,0⟩

def geometryFromSlice (t : Ticket) (s : Rows.Slice) : TicketGeometry :=
  ⟨s,⟨t.2.2.1,0,0,(fun _=>dummyReq),(fun _=>⟨0,0,0,0⟩),sliceParking t s⟩⟩

def SliceTicketGood (n : Nat) (wins : List Nat) (t : Ticket) (s : Rows.Slice) :=
  Rows.SliceOK s ∧ s.R=t.2.2.2-t.2.2.1 ∧ s.holes s.R≤(n:Int) ∧
  ∀ i,1≤i→i<s.R→(Rows.win (Rows.make s) i).length=wins.getD (t.2.2.1+i) 0

theorem geometry_from_slice_good (n : Nat) (wins : List Nat) (t : Ticket) (s : Rows.Slice)
    (h:SliceTicketGood n wins t s) : (geometryFromSlice t s).good n wins t :=
  ⟨h.1,h.2.1,h.2.2.1,rfl,rfl,h.2.2.2⟩

theorem geometry_from_slice_last (t : Ticket) (s : Rows.Slice) (d : Int) (hd:0≤d) :
    (geometryFromSlice t s).template.park.last d≤d :=
  make_parking_last_bound _ _ _ _ _ d hd

theorem slice_gap_sum (s : Rows.Slice) (h:Rows.SliceOK s) (r : Nat) (rn:r≤s.N) :
    ((List.range r).map fun i=>s.pos (i+1)-s.pos i).sum=s.pos r-s.pos 0 := by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [List.range_succ,List.map_append,Scan.Phys.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ih (by omega)]
    have a:=slice_pos_mono h 0 r (by omega) (by omega)
    have b:=h.increasing r (by omega)
    omega

theorem slice_gaps_positive (s : Rows.Slice) (h:Rows.SliceOK s) :
    ∀ d∈sliceGaps s,1≤d := by
  intro d m
  obtain ⟨i,im,rfl⟩:=List.mem_map.mp m
  have a: i<s.R:=List.mem_range.mp im
  have b:=h.increasing i (by have:=h.finish;omega)
  omega

theorem slice_gaps_length (s : Rows.Slice) : (sliceGaps s).length=s.R := by simp [sliceGaps]

theorem cutsFrom_idx (p : Nat) (gaps : List Nat) (i : Nat) (hi:i≤gaps.length) :
    (cutsFrom p gaps)[i]?=some (p+(gaps.take i).sum) := by
  induction gaps generalizing p i with
  | nil=>have e:i=0:=by simp at hi;omega
         subst i; simp [cutsFrom]
  | cons d ds ih=>
    cases i with
    | zero=>simp [cutsFrom]
    | succ i=>
      have e:=ih (p+d) i (by simp at hi;omega)
      simpa [cutsFrom,Nat.add_assoc] using e

theorem slice_cut_exact (s : Rows.Slice) (h:Rows.SliceOK s) (i : Nat) (hi:i≤s.R) :
    (cutsFrom 0 (sliceGaps s))[i]?=some (s.pos i-s.pos 0) := by
  have a:=cutsFrom_idx 0 (sliceGaps s) i (by rw [slice_gaps_length];exact hi)
  have eq:(sliceGaps s).take i=(List.range i).map (fun j=>s.pos (j+1)-s.pos j) := by
    unfold sliceGaps
    rw [←List.map_take,List.take_range]
    simp [Nat.min_eq_left hi]
  rw [eq,slice_gap_sum s h i (by have:=h.finish;omega),Nat.zero_add] at a
  exact a

#print axioms geometry_from_slice_good
#print axioms geometry_from_slice_last
#print axioms slice_gap_sum
#print axioms slice_gaps_positive
#print axioms cutsFrom_idx
#print axioms slice_cut_exact

theorem stations_last_gap (p : Nat) (gaps : List Nat) (ne:gaps≠[]) :
    ∃ last gap,(stationsFrom p gaps).getLast?=some last ∧ gap∈gaps ∧ last+gap=p+gaps.sum := by
  induction gaps generalizing p with
  | nil=>contradiction
  | cons d ds ih=>
    cases ds with
    | nil=>exact ⟨p,d,rfl,by simp,by simp⟩
    | cons e es=>
      obtain ⟨last,gap,eq,mem,tot⟩:=ih (p+d) (by simp)
      refine ⟨last,gap,?_,by simp [mem],?_⟩
      · simpa [stationsFrom,List.getLast?_cons] using eq
      · simp only [List.sum_cons] at tot ⊢
        omega

theorem slice_parking_geometry (s : Rows.Slice) (h:Rows.SliceOK s) (k : Nat)
    (rp:0<s.R) (light:∀ d∈sliceGaps s,8*d<k) :
    let gaps:=sliceGaps s
    let ps:=stationsFrom 0 gaps
    let final:=ps.getLast?.getD 0
    ParkingGeometry k gaps.sum final ps ∧ gaps.sum≤final+k-1 := by
  have ne:sliceGaps s≠[] := by
    intro e
    have g:=slice_gaps_length s
    rw [e] at g
    simp at g
    omega
  obtain ⟨last,eq,geo⟩:=parking_geometry_from_gaps k (sliceGaps s) ne (slice_gaps_positive s h) light
  obtain ⟨other,gap,lastEq,gm,sum⟩:=stations_last_gap 0 (sliceGaps s) ne
  rw [eq] at lastEq
  have e:other=last := (Option.some.inj lastEq).symm
  subst other
  dsimp only
  rw [eq]
  simp only [Option.getD_some]
  refine ⟨geo,?_⟩
  have l:=light gap gm
  omega

theorem cutsFrom_sorted (p : Nat) (gaps : List Nat) :
    (cutsFrom p gaps).Pairwise (·≤·) := by
  have low (p : Nat) (gs : List Nat) : ∀ q∈cutsFrom p gs,p≤q := by
    induction gs generalizing p with
    | nil=>simp [cutsFrom]
    | cons d ds ih=>
      intro q m
      rcases List.mem_cons.mp m with rfl|m
      · omega
      · have e:=ih (p+d) q m
        omega
  induction gaps generalizing p with
  | nil=>simp [cutsFrom]
  | cons d ds ih=>
    apply List.pairwise_cons.mpr
    exact ⟨fun q m=>Nat.le_trans (by omega) (low (p+d) ds q m),ih (p+d)⟩

theorem cutsFrom_cap (p : Nat) (gaps : List Nat) : ∀ q∈cutsFrom p gaps,q≤p+gaps.sum := by
  induction gaps generalizing p with
  | nil=>simp [cutsFrom]
  | cons d ds ih=>
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · simp
    · have e:=ih (p+d) q m
      simp;omega

theorem slice_parking_need_exact (t : Ticket) (s : Rows.Slice) (h:Rows.SliceOK s)
    (rp:0<s.R) (light:∀ d∈sliceGaps s,8*d<t.2.1) (i : Nat) (hi:i≤s.R) :
    let gaps:=sliceGaps s
    let ps:=stationsFrom 0 gaps
    let geo:ParkingGeometry t.2.1 gaps.sum (ps.getLast?.getD 0) ps := (slice_parking_geometry s h t.2.1 rp light).1
    let q:=(sliceParking t s).need i
    (s.pos i-s.pos 0:Nat)≤AFParkGreedy.reach (parkStations geo) t.2.1 ((t.2.1:Int)-1) q ∧
    ∀ j<q,¬(s.pos i-s.pos 0:Nat)≤AFParkGreedy.reach (parkStations geo) t.2.1 ((t.2.1:Int)-1) j := by
  let gs:=sliceGaps s
  let ps:=stationsFrom 0 gs
  let final:=ps.getLast?.getD 0
  let cuts:=cutsFrom 0 gs
  have g:=slice_parking_geometry s h t.2.1 rp light
  change ParkingGeometry t.2.1 gs.sum final ps ∧ gs.sum≤final+t.2.1-1 at g
  have rd:cuts[i]?=some (s.pos i-s.pos 0) := slice_cut_exact s h i hi
  obtain ⟨il,ie⟩:=List.getElem?_eq_some_iff.mp rd
  have z:=make_parking_need g.1 cuts (cutsFrom_sorted 0 gs)
    (fun c m=>by have e:=cutsFrom_cap 0 gs c m;omega) g.2 i il
  simp only [ie] at z
  exact z

#print axioms stations_last_gap
#print axioms slice_parking_geometry
#print axioms cutsFrom_sorted
#print axioms cutsFrom_cap
#print axioms slice_parking_need_exact

theorem ticket_slice_light (n : Nat) (xs : List SchedUnit) (t : Ticket) (s : Rows.Slice)
    (actual:xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (tm:t∈allTickets n xs) (non:t.2.2.1+1<t.2.2.2)
    (R:s.R=t.2.2.2-t.2.2.1)
    (mass:∀ i<s.R,∀ u, xs[t.2.2.1+i]?=some u→s.pos (i+1)-s.pos i≤u.w) :
    ∀ d∈sliceGaps s,8*d<t.2.1 := by
  obtain ⟨K,km,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨b,bm,tm⟩:=List.mem_flatMap.mp tm
  obtain ⟨k,kk,rfl⟩:=List.mem_map.mp tm
  have kp:1≤K ∧ K≤n:=(scale_props n).1 K km
  have kb:K≤k := (inventory_in_span n K k kp.1 kp.2).mp kk |>.1
  have B:K≤budget n K := (budget_spec n K kp.2 kp.1).2.1
  have bl:=partition_bounds (schedule_partition B xs).1 b bm
  intro d dm
  obtain ⟨i,im,rfl⟩:=List.mem_map.mp dm
  have ir:i<s.R:=List.mem_range.mp im
  have li:b.first+i<xs.length:=by dsimp only at R;omega
  let u:=xs[b.first+i]'li
  have rd:xs[b.first+i]?=some u:=List.getElem?_eq_getElem li
  have gap:=mass i ir u rd
  have p:=nonsingleton_light n K (budget n K) k xs actual kp.2 kb b bm non (b.first+i) u (by omega)
    (by dsimp only at R;omega) rd
  change 8*(s.pos (i+1)-s.pos i)<k
  omega

open Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

set_option maxHeartbeats 1800000 in
theorem full_charge_canonical_parking (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (n : Nat) (ne:n=T.vertices.length)
    (xs : List SchedUnit) (wins : List Nat) (len:wins.length=xs.length)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen:xs.length≤n) (win:wins.sum≤6*n) (pos:∀ u∈xs,1≤u.w)
    (actual:xs.map SchedUnit.T=thresholds n (xs.map SchedUnit.w))
    (as : List SiteArgs) (h:SitePlan n xs wins len 0 as)
    (r H holes tasks : Nat) (hr:H≤r) (hn:holes≤n) (tn:tasks≤n)
    (fee : Label→Int) (pref : Int→Int)
    (matrix : CurveRun→BatchGroup→Audit.Matrix) (priority : CurveRun→Round2.Priority)
    (slices : Ticket→Rows.Slice)
    (geom:∀ t∈allTickets n xs,SliceTicketGood n wins t (slices t))
    (capacity:∀ t∈allTickets n xs,∀ i,1≤i→i≤(slices t).R→
      (slices t).holes i≤(n:Int) ∧ (slices t).tasks i≤(n:Int))
    (word:∀ p∈runCausal n xs wins (fullSelectorRule matrix priority) (fun t=>geometryFromSlice t (slices t)) 0 as
      (initialAfter (wholeFastLabels G s A) r H holes tasks fee pref (fullSelectorRule matrix priority)) [],
      ∀ v∈p.1.kept,Bridge.Word v.c) :
    let sel:=fullSelectorRule matrix priority
    let geometry:=fun t=>geometryFromSlice t (slices t)
    let f:=initialAfter (wholeFastLabels G s A) r H holes tasks fee pref sel
    let events:=(runCausal n xs wins sel geometry 0 as f []).map Prod.fst
    let cs:=geometryCalls n xs events geometry
    let input:=(events.map fun e=>e.kept.length).sum
    let rows:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)≤50000000*(n+3)*(n+3) :=
  full_charge_causal_tickets G vs ns va ha n ne xs wins len mass th ulen win pos actual as h
    r H holes tasks hr hn tn fee pref (fullSelectorRule matrix priority) (full_selector_bound matrix priority)
    (fun t=>geometryFromSlice t (slices t))
    (fun t tm=>geometry_from_slice_good n wins t (slices t) (geom t tm)) capacity
    (fun t _ d hd=>geometry_from_slice_last t (slices t) d hd) word

#print axioms ticket_slice_light
#print axioms full_charge_canonical_parking

end P2775Temporal.AFBridge