import AFParkingReplay
import AFParkGreedy
namespace AFParkCoords
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFParking AFParkGreedy

def stationCoords (i:Int):List (Layer×Pick)→List Int
  | []=>[]
  | (r,p)::xs=>
    if 1≤r.canStop then i::stationCoords (i+1) xs else stationCoords (i+1) xs

theorem stationCoords_bounds (xs:List (Layer×Pick)) (i p:Int)
    (hm:p∈stationCoords i xs):i≤p∧p<i+xs.length := by
  induction xs generalizing i with
  | nil=>simp [stationCoords] at hm
  | cons x xs ih=>
    obtain ⟨r,q⟩:=x
    simp only [stationCoords] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl|hm
      · simp;omega
      · have hh:=ih (i+1) hm
        simp;omega
    · have hh:=ih (i+1) hm
      simp;omega

theorem station_at_head (r:Layer) (p:Pick) (xs:List (Layer×Pick)) (i:Int):
    i∈stationCoords i ((r,p)::xs)↔1≤r.canStop := by
  have hn:i∉stationCoords (i+1) xs:=by intro hm;have hh:=stationCoords_bounds xs (i+1) i hm;omega
  by_cases h:1≤r.canStop <;> simp [stationCoords,hn,h]

theorem station_after_head (r:Layer) (p:Pick) (xs:List (Layer×Pick)) (i q:Int) (hq:i<q):
    q∈stationCoords i ((r,p)::xs)↔q∈stationCoords (i+1) xs := by
  have hn:q≠i:=by omega
  by_cases h:1≤r.canStop <;> simp [stationCoords,h,hn]

def positionRule (k reach start:Int):List Int→Prop
  | []=>True
  | p::ps=>start≤p ∧ p≤reach-2 ∧ positionRule k (p+k-1) (p+1) ps

def finalReach (k r:Int):List Int→Int
  | []=>r
  | p::ps=>finalReach k (p+k-1) ps

theorem position_start_mono {k r s t:Int} {ps:List Int} (h:positionRule k r t ps) (hs:s≤t):
    positionRule k r s ps := by
  cases ps with
  | nil=>trivial
  | cons p ps=>exact ⟨by have :=h.1;omega,h.2⟩

theorem positions_lower {k r start:Int} {ps:List Int} (h:positionRule k r start ps):
    ∀ p∈ps,start≤p := by
  induction ps generalizing r start with
  | nil=>simp
  | cons p ps ih=>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact h.1
    · have hh:=ih h.2.2 q hm
      have hl:=h.1
      omega

theorem positions_after {k r start p:Int} {ps:List Int} (h:positionRule k r start (p::ps)):
    ∀ q∈ps,p<q := by
  intro q hq
  have hh:=positions_lower h.2.2 q hq
  omega

theorem final_reach_single {k r p:Int} {ps:List Int}:
    finalReach k r (p::ps)=finalReach k (p+k-1) ps:=rfl

-- Realize every strictly ordered feasible sequence of parking coordinates
-- as an actual row-wise availability plan with exact number of parks.
theorem plan_from_positions (k R i:Int) (xs:List (Layer×Pick)) (ps:List Int)
    (valid:positionRule k R i ps)
    (hsub:∀ p∈ps,p∈stationCoords i xs)
    (ht:∀ q∈xs,q.1.terminal=false)
    (hend:i+xs.length≤finalReach k R ps):
    ∃ zs,AvailPlan k (R-i) xs zs (finalReach k R ps-i-xs.length)∧stopCount zs=ps.length := by
  induction xs generalizing i R ps with
  | nil=>
    cases ps with
    | nil=>exact ⟨[],by simp [finalReach];exact .nil _,rfl⟩
    | cons p ps=>have hm:=hsub p (by simp);simp [stationCoords] at hm
  | cons q xs ih=>
    obtain ⟨r,p⟩:=q
    have ht0:=ht (r,p) (by simp)
    have htt:∀ q∈xs,q.1.terminal=false:=fun q hq=>ht q (by simp [hq])
    cases ps with
    | nil=>
      have htail:i+1+xs.length≤finalReach k R []:=by simp [finalReach] at hend ⊢;omega
      obtain ⟨zs,hplan,hcnt⟩:=ih R (i+1) [] (by trivial) (by simp) htt htail
      have ha:1≤R-i:=by simp [finalReach] at hend;omega
      have he:stepAvail k (R-i) false=R-(i+1):=by simp [stepAvail];omega
      have hend':finalReach k R []-(i+1)-xs.length=finalReach k R []-i-((r,p)::xs).length:=by simp;omega
      refine ⟨false::zs,?_,by simp [stopCount,mode,hcnt]⟩
      rw [hend',←he] at hplan
      exact .cons (by simpa [mode] using ha) (by simp [mode]) ht0 hplan
    | cons z zs=>
      obtain ⟨hl,hu,hrest⟩:=valid
      have hm:=hsub z (by simp)
      by_cases he:z=i
      · subst z
        have hc:1≤r.canStop:=(station_at_head r p xs i).mp hm
        have hsub':∀ q∈zs,q∈stationCoords (i+1) xs:=by
          intro q hq
          have h1':i+1≤q:=positions_lower hrest q hq
          have h1:i<q:=by omega
          exact (station_after_head r p xs i q h1).mp (hsub q (by simp [hq]))
        have htail:i+1+xs.length≤finalReach k (i+k-1) zs:=by simp [finalReach] at hend;omega
        obtain ⟨flags,hplan,hcnt⟩:=ih (i+k-1) (i+1) zs hrest hsub' htt htail
        have ha:2≤R-i:=by omega
        have he:stepAvail k (R-i) true=i+k-1-(i+1):=by simp [stepAvail];omega
        have hend':finalReach k (i+k-1) zs-(i+1)-xs.length=finalReach k R (i::zs)-i-((r,p)::xs).length:=by simp [finalReach];omega
        refine ⟨true::flags,?_,by simp [stopCount,mode,hcnt];omega⟩
        rw [hend',←he] at hplan
        exact .cons (by simpa [mode] using ha) (by simpa [mode] using hc) ht0 hplan
      · have hgt:i<z:=by omega
        have hsub':∀ q∈z::zs,q∈stationCoords (i+1) xs:=by
          intro q hq
          have h1:i<q:=by
            rcases List.mem_cons.mp hq with rfl|hq
            · exact hgt
            · have hh:=positions_lower hrest q hq;omega
          exact (station_after_head r p xs i q h1).mp (hsub q hq)
        have hv':positionRule k R (i+1) (z::zs):=⟨by omega,hu,hrest⟩
        have htail:i+1+xs.length≤finalReach k R (z::zs):=by simp at hend;omega
        obtain ⟨flags,hplan,hcnt⟩:=ih R (i+1) (z::zs) hv' hsub' htt htail
        have ha:1≤R-i:=by omega
        have he':stepAvail k (R-i) false=R-(i+1):=by simp [stepAvail];omega
        have hend':finalReach k R (z::zs)-(i+1)-xs.length=finalReach k R (z::zs)-i-((r,p)::xs).length:=by simp;omega
        refine ⟨false::flags,?_,by simp [stopCount,mode,hcnt]⟩
        rw [hend',←he'] at hplan
        exact .cons (by simpa [mode] using ha) (by simp [mode]) ht0 hplan
-- Extract exact chronological stop coordinates from ANY real row plan.
theorem plan_to_positions {k a A:Int} {xs:List (Layer×Pick)} {zs:List Bool}
    (h:AvailPlan k a xs zs A) (i:Int):
    ∃ ps,positionRule k (a+i) i ps ∧
      (∀ p∈ps,p∈stationCoords i xs) ∧
      finalReach k (a+i) ps=A+i+xs.length ∧ ps.length=stopCount zs := by
  induction h generalizing i with
  | nil=>exact ⟨[],by trivial,by simp,by simp [finalReach],rfl⟩
  | @cons a r p z xs zs u ha hc ht htplan ih=>
    obtain ⟨ps,hvalid,hsub,hfin,hcnt⟩:=ih (i+1)
    cases z with
    | false=>
      have he:stepAvail k a false+(i+1)=a+i:=by simp [stepAvail];omega
      rw [he] at hvalid hfin
      refine ⟨ps,position_start_mono hvalid (by omega),?_,?_,by simp [stopCount,mode,hcnt]⟩
      · intro q hq
        have hb:=stationCoords_bounds xs (i+1) q (hsub q hq)
        exact (station_after_head r p xs i q (by omega)).mpr (hsub q hq)
      · simp;omega
    | true=>
      have he:stepAvail k a true+(i+1)=i+k-1:=by simp [stepAvail];omega
      rw [he] at hvalid hfin
      have h2:2≤a:=by simpa [mode] using ha
      refine ⟨i::ps,⟨by omega,by omega,hvalid⟩,?_,?_,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|hm
        · apply (station_at_head r p xs _).mpr
          simpa [mode] using hc
        · have hb:=stationCoords_bounds xs (i+1) q (hsub q hm)
          exact (station_after_head r p xs i q (by omega)).mpr (hsub q hm)
      · simp [finalReach];omega
      · simp [stopCount,mode,hcnt];omega

theorem reach_next_bound (S:Stations) (k a R p:Int) (j:Nat)
    (hR:R≤reach S k a j) (hp:p≤R-2) (hm:p∈S.pos):
    p+k-1≤reach S k a (j+1) := by
  cases j with
  | zero=>
    change R≤a at hR
    have hh:=furthest_max S.pos (a-2) p hm (by omega)
    change p≤g S k a 0 at hh
    change p+k-1≤g S k a 0+k-1
    omega
  | succ j=>
    change R≤g S k a j+k-1 at hR
    have hh:=furthest_max S.pos (g S k a j+k-3) p hm (by omega)
    change p≤g S k a (j+1) at hh
    change p+k-1≤g S k a (j+1)+k-1
    omega

theorem positions_greedy_bound (S:Stations) (k a R i:Int) (ps:List Int) (j:Nat)
    (h:positionRule k R i ps) (hsub:∀ p∈ps,p∈S.pos) (hR:R≤reach S k a j):
    finalReach k R ps≤reach S k a (j+ps.length) := by
  induction ps generalizing R i j with
  | nil=>simpa [finalReach] using hR
  | cons p ps ih=>
    have hnext:=reach_next_bound S k a R p j hR h.2.1 (hsub p (by simp))
    have hh:=ih (p+k-1) (p+1) (j+1) h.2.2 (fun q hm=>hsub q (by simp [hm])) hnext
    change finalReach k (p+k-1) ps≤reach S k a (j+(p::ps).length)
    rw [show j+(p::ps).length=(j+1)+ps.length by simp;omega]
    exact hh

-- For a genuine actual row plan, farthest-greedy never has less available
-- inventory with the same number of parking operations.
theorem actual_greedy_bound {k a A:Int} {xs:List (Layer×Pick)} {zs:List Bool}
    (h:AvailPlan k a xs zs A) (S:Stations) (hs:S.pos=stationCoords 0 xs):
    A+(xs.length:Int)≤reach S k a (stopCount zs) := by
  obtain ⟨ps,hvalid,hsub,hfin,hcnt⟩:=plan_to_positions h 0
  have hv:positionRule k a 0 ps:=by simpa using hvalid
  have hsub':∀ p∈ps,p∈S.pos:=by rw [hs];exact hsub
  have hh:=positions_greedy_bound S k a a 0 ps 0 hv hsub' (by simp [reach])
  simp [hcnt] at hh
  simp at hfin
  omega

def gList (S:Stations) (k a:Int):Nat→List Int
  | 0=>[]
  | n+1=>gList S k a n++[g S k a n]

theorem gList_length (S:Stations) (k a:Int) (r:Nat):(gList S k a r).length=r := by
  induction r with
  | zero=>rfl
  | succ r ih=>simp [gList,ih]

theorem gList_members (S:Stations) (k a:Int) (r:Nat) (p:Int):
    p∈gList S k a r↔∃ j<r,p=g S k a j := by
  induction r with
  | zero=>simp [gList]
  | succ r ih=>
    simp only [gList,List.mem_append,List.mem_singleton,ih]
    constructor
    · intro h
      rcases h with ⟨j,hj,he⟩|he
      · exact ⟨j,by omega,he⟩
      · exact ⟨r,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases h:j=r
      · exact .inr (by rwa [h] at he)
      · exact .inl ⟨j,by omega,he⟩

theorem finalReach_append (k R:Int) (ps:List Int) (p:Int):
    finalReach k R (ps++[p])=p+k-1 := by
  induction ps generalizing R with
  | nil=>rfl
  | cons q qs ih=>exact ih (q+k-1)

theorem finalReach_gList (S:Stations) (k a:Int) (r:Nat):
    finalReach k a (gList S k a r)=reach S k a r := by
  cases r
  · rfl
  · exact finalReach_append _ _ _ _

theorem append_position_rule (k R i:Int) (ps:List Int) (p:Int)
    (h:positionRule k R i ps) (hi:i≤p) (hp:p≤finalReach k R ps-2)
    (hord:∀ q∈ps,q<p):
    positionRule k R i (ps++[p]) := by
  induction ps generalizing R i with
  | nil=>exact ⟨hi,hp,by trivial⟩
  | cons q qs ih=>
    have hq:q<p:=hord q (by simp)
    refine ⟨h.1,h.2.1,?_⟩
    exact ih (q+k-1) (q+1) h.2.2 (by omega) hp (fun z hz=>hord z (by simp [hz]))

theorem realCount_prev (S:Stations) (k a:Int) (hk:3≤k) (r:Nat)
    (h:realCount S k a (r+1)):realCount S k a r := by
  cases r with
  | zero=>trivial
  | succ r=>
    cases r with
    | zero=>trivial
    | succ j=>
      have hh:=g_monotone S k a hk j
      change g S k a (j+1)<S.last at h
      change g S k a j<S.last
      omega

theorem gList_valid (S:Stations) (k a:Int) (hk:4≤k) (ha:2≤a)
    (hgap:noBigGap S k) (r:Nat) (hreal:realCount S k a r):
    positionRule k a 0 (gList S k a r) := by
  induction r with
  | zero=>trivial
  | succ r ih=>
    have hprev:=ih (realCount_prev S k a (by omega) r hreal)
    have hpos:0≤g S k a r:=(g_bound S k a r).1
    have hbound:g S k a r≤finalReach k a (gList S k a r)-2:=by
      rw [finalReach_gList]
      cases r with
      | zero=>exact g_first_bound S k a ha
      | succ j=>
        have hh:=g_next_bound S k a (by omega) j
        change g S k a (j+1)≤g S k a j+k-1-2
        omega
    have hlt:∀ q∈gList S k a r,q<g S k a r:=by
      intro q hq
      obtain ⟨j,hj,he⟩:=(gList_members S k a r q).mp hq
      cases r with
      | zero=>omega
      | succ m=>
        have hreal':g S k a m<S.last:=hreal
        have hstrict:=g_strict_until_last S k a hgap m hreal'
        have hmono:=g_mono_count S k a (by omega) (show j≤m by omega)
        rw [he];omega
    exact append_position_rule k a 0 _ _ hprev hpos hbound hlt

-- Construct the exact flag plan used by the greedy candidate.
theorem greedy_actual_plan (S:Stations) (k a:Int) (hk:4≤k) (ha:2≤a)
    (hgap:noBigGap S k) (xs:List (Layer×Pick)) (hs:S.pos=stationCoords 0 xs)
    (ht:∀ q∈xs,q.1.terminal=false) (r:Nat) (hreal:realCount S k a r)
    (hend:(xs.length:Int)≤reach S k a r):
    ∃ zs,AvailPlan k a xs zs (reach S k a r-xs.length) ∧ stopCount zs=r := by
  have hv:=gList_valid S k a hk ha hgap r hreal
  have hsub:∀ p∈gList S k a r,p∈stationCoords 0 xs:=by
    intro p hp
    obtain ⟨j,hj,he⟩:=(gList_members S k a r p).mp hp
    rw [←hs,he]
    exact g_mem S k a j
  obtain ⟨zs,hplan,hcnt⟩:=plan_from_positions k a 0 xs (gList S k a r) hv hsub ht (by rw [finalReach_gList];omega)
  rw [gList_length] at hcnt
  rw [finalReach_gList] at hplan
  exact ⟨zs,by simpa using hplan,hcnt⟩
theorem sat_all_nonterminal {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c):∀ q∈xs,q.1.terminal=false := by
  induction h with
  | nil=>simp
  | @cons t r p xs u n g h ih=>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · by_cases ht:r.terminal=true
      · have hy:=g.legal.last ht
        have hh:=g.release
        omega
      · exact Bool.eq_false_iff.mpr ht
    · exact ih q hm

-- For a specific genuine saturated AF prefix, select one of the four
-- actual greedy parking options, reconstruct its legal run, and preserve
-- or improve every arbitrary continuation. Exact q is the minimum count
-- from maximum initial a=k-1, and each emitted park count is real.
theorem actual_four_candidates {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t)
    (hk:4≤stock t) (ha:2≤t.a) (hl:1≤t.l)
    (S:Stations) (hs:S.pos=stationCoords 0 xs)
    (hgap:noBigGap S (stock t))
    {rest:List Layer} {d:Int} (tail:Run u rest d):
    ∃ q j flags,
      ((xs.length:Int)≤reach S (stock t) (stock t-1) q) ∧
      (∀ i<q,¬(xs.length:Int)≤reach S (stock t) (stock t-1) i) ∧
      q≤j∧j≤q+3∧realCount S (stock t) t.a j∧
      j≤stopCount (oldModes xs)∧
      AvailPlan (stock t) t.a xs flags (reach S (stock t) t.a j-xs.length)∧
      stopCount flags=j∧
      (∃ e,Run t (xs.map Prod.fst++rest) e∧e≤c+d) := by
  let k:=stock t
  let r:=stopCount (oldModes xs)
  have hcap:t.a≤k-1:=by dsimp [k];unfold stock AFFixed.stock;omega
  have hend:S.last<(xs.length:Int):=by
    have hh:=S.last_mem
    rw [hs] at hh
    simpa using (stationCoords_bounds xs 0 S.last hh).2
  have hold:=original_avail_plan h
  have hbound:=actual_greedy_bound hold S hs
  change u.a+(xs.length:Int)≤reach S k t.a r at hbound
  have hvalid:=sat_run_valid h hv
  have hnon:=hvalid.1
  have hr:(xs.length:Int)≤reach S k t.a r:=by omega
  have hmax:=reach_a_mono S k t.a (k-1) hcap r
  have hmaxfeas:(xs.length:Int)≤reach S k (k-1) r:=by omega
  obtain ⟨q,hqr,hq,hmin⟩:=least_exists_below (fun j=>(xs.length:Int)≤reach S k (k-1) j) r hmaxfeas
  obtain ⟨j,hqj,hj3,hjr,hreal,hrch⟩:=
    four_candidates S k t.a xs.length hk ha hcap hgap hend r hr q hq hmin
  have hfeas:(xs.length:Int)≤reach S k t.a j:=by omega
  obtain ⟨flags,hplan,hcnt⟩:=greedy_actual_plan S k t.a hk ha hgap xs hs (sat_all_nonterminal h) j hreal hfeas
  have hmore:u.a≤reach S k t.a j-xs.length:=by omega
  obtain ⟨e,he,hcost⟩:=parking_dominance h hv rfl rfl hplan hmore tail
  exact ⟨q,j,flags,hq,hmin,hqj,hj3,hreal,hjr,hplan,hcnt,e,he,by omega⟩

-- To copy any other initial availability at the same fixed inventory,
-- at most one extra genuine greedy parking is enough. This is the
-- mathematical guarantee for the price-tier exchange.
theorem one_extra_parking (S:Stations) (k a₀ a₁:Int) (hk:4≤k)
    (h₀:a₀≤k-1) (h₁:2≤a₁) (r:Nat):
    ∃ j,j≤r+1∧realCount S k a₁ j∧reach S k a₀ r≤reach S k a₁ j := by
  have hmax:=reach_a_mono S k a₀ (k-1) h₀ r
  have hshift:=shifted_reach S k a₁ (by omega) h₁ r
  obtain ⟨j,hj,hreal,hreach⟩:=compress_real_count S k a₁ (by omega) (r+1)
  exact ⟨j,hj,hreal,by omega⟩
end AFParkCoords
#print axioms AFParkCoords.stationCoords_bounds
#print axioms AFParkCoords.station_at_head
#print axioms AFParkCoords.station_after_head
#print axioms AFParkCoords.position_start_mono
#print axioms AFParkCoords.positions_lower
#print axioms AFParkCoords.positions_after
#print axioms AFParkCoords.plan_from_positions

#print axioms AFParkCoords.plan_to_positions
#print axioms AFParkCoords.reach_next_bound
#print axioms AFParkCoords.positions_greedy_bound
#print axioms AFParkCoords.actual_greedy_bound
#print axioms AFParkCoords.gList_length
#print axioms AFParkCoords.gList_members
#print axioms AFParkCoords.finalReach_append
#print axioms AFParkCoords.finalReach_gList
#print axioms AFParkCoords.append_position_rule
#print axioms AFParkCoords.realCount_prev
#print axioms AFParkCoords.gList_valid
#print axioms AFParkCoords.greedy_actual_plan
#print axioms AFParkCoords.sat_all_nonterminal
#print axioms AFParkCoords.actual_four_candidates
#print axioms AFParkCoords.one_extra_parking

