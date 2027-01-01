import AFHighClass
namespace AFHighDispatch
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical AFMain AFProgress AFZeroSmall AFHighSource AFHighClass
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

theorem sat_first_stock {t:State} {r:Layer} {p:Pick} (h:AFFixed.Saturated r t p):
    1≤t.a:=by
  have hu:=h.legal.available
  have hs:=h.spend
  omega

theorem sat_start_small {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (ha:t.a<2) (hne:xs≠[]):
    xs.length=1∧u.a=0:=by
  cases h with
  | nil=>contradiction
  | @cons t r p xs u n g tail=>
    have hs:=g.spend
    have hav:=g.legal.available
    have hbit:=g.legal.bit
    have hz:p.stop=0:=by omega
    have ha1:t.a=1:=by omega
    have hx:greedy r t p=1:=by omega
    have hb:balance r t p (greedy r t p)≤0:=by
      have pos:=g.positive
      change 0<max 0 (-balance r t p (greedy r t p)) at pos
      omega
    have hzero:(out r t p (greedy r t p)).a=0:=by
      simp [out,P2775Temporal.AFBridge.out,hz,hx,ha1,show balance r t p (greedy r t p)=balance r t p 1 by rw [hx]]
      rw [hx] at hb
      omega
    cases tail with
    | nil=>exact ⟨rfl,hzero⟩
    | cons q tail=>
      have hh:=sat_first_stock q
      change 1≤(out r t p (greedy r t p)).a at hh
      omega

theorem saturated_nonempty_positive {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hne:xs≠[]):0<u.b:=by
  induction h with
  | nil=>contradiction
  | @cons t r p ys u n g tail ih=>
    by_cases hnil:ys=[]
    · subst ys;cases tail;exact g.positive
    · exact ih hnil

theorem sat_debt_nonincrease {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c):u.b≤t.b:=by
  have hh:=(AFFixed.fixed_prefix t u xs c h).2.1
  have paid_nonneg (zs:List (Layer×Pick)):0≤AFFixed.totalPaid zs:=by
    induction zs with
    | nil=>simp [AFFixed.totalPaid]
    | cons x xs ih=>
      cases x with
      | mk r p=>
        have hp:0≤AFFixed.paid r p:=by unfold AFFixed.paid;omega
        change 0≤AFFixed.paid r p+AFFixed.totalPaid xs
        omega
  have hp:=paid_nonneg xs
  omega

theorem small_stock_growth {t u:State} {qs:List Raw} {c:Int} {cur:LayerUnit}
    (h:RawTrace t qs u c) (hs:qs.map Raw.r=cur.rows) (hr:cur.real)
    {T:Int} (small:AFShort.stock t≤T):
    AFShort.stock u≤T+3*cur.weight:=by
  have hh:=(AFShort.trace_stock_bounds h).2
  have hw:AFShort.weight qs=cur.weight:=by rw [layer_weight_eq,hs,layer_unit_weight cur hr]
  rw [hw] at hh
  omega

theorem saturated_low_debt {e:State} {cur:LayerUnit} {tail:List Layer} {n:Int}
    (h:UnitSaturated e cur tail n) (low:e.b≤32):
    ∃ xs w c d,xs.map Prod.fst=cur.rows∧AFFixed.SatRun e xs w c∧Run w tail d∧c+d=n∧w.b≤32:=by
  obtain ⟨xs,w,c,d,he,hg,hr,hcost⟩:=h
  have hh:=sat_debt_nonincrease hg
  exact ⟨xs,w,c,d,he,hg,hr,hcost,by omega⟩

theorem saturated_small_a {e:State} {cur:LayerUnit} {tail:List Layer} {n:Int}
    (h:UnitSaturated e cur tail n) (small:e.a<2):
    ∃ xs w c d,xs.map Prod.fst=cur.rows∧AFFixed.SatRun e xs w c∧Run w tail d∧c+d=n∧w.a=0∧cur.rows.length=1:=by
  obtain ⟨xs,w,c,d,he,hg,hr,hcost⟩:=h
  have hne:xs≠[]:=by intro h;rw [h] at he;simp [LayerUnit.rows] at he
  obtain ⟨hlen,ha⟩:=sat_start_small hg small hne
  have hc:=congrArg List.length he
  simp at hc
  exact ⟨xs,w,c,d,he,hg,hr,hcost,ha,by omega⟩

theorem zero_a_no_saturated {e:State} {cur:LayerUnit} {tail:List Layer} {n:Int}
    (ha:e.a=0):¬UnitSaturated e cur tail n:=by
  intro h
  obtain ⟨xs,w,c,d,he,hg,hr,hcost⟩:=h
  have hne:xs≠[]:=by intro h;rw [h] at he;simp [LayerUnit.rows] at he
  cases hg with
  | nil=>contradiction
  | cons g tail=>have :=sat_first_stock g;omega

#print axioms sat_start_small
#print axioms saturated_nonempty_positive
#print axioms sat_debt_nonincrease
#print axioms small_stock_growth
#print axioms saturated_low_debt
#print axioms saturated_small_a
#print axioms zero_a_no_saturated

theorem positive_prefix {t:State} {xs ys:List Raw} (h:AFShort.allDebtPositive t (xs++ys)):
    AFShort.allDebtPositive t xs:=by
  induction xs generalizing t with
  | nil=>trivial
  | cons q xs ih=>exact ⟨h.1,ih h.2⟩

-- A zero reached inside a high-stock unit cannot be followed by debt>8
-- at its end. Otherwise the last zero yields a shortage, with four
-- positive following cuts, contradicting the actual source short theorem.
theorem high_unit_zero_exit {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {e:Entry}
    (he:RealEntry T s A pre e) (old:List LayerUnit) (cur:LayerUnit)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8)
    (hreal:∀ u∈old,u.real) (hcur:cur.real)
    {qs tail:List Raw} {u endpoint:State} {c d:Int}
    (h:RawTrace e.state qs u c) (hg:AFShort.allGreedy e.state qs)
    (hqs:qs.map Raw.r=cur.rows)
    (post:RawTrace u tail endpoint d) (fin:Finished endpoint)
    (rowsEq:rows T s A=pre++(qs++tail).map Raw.r)
    (opt:AFGlobal.PhysicalOpt T s A B) (bound:e.cost+c+d+T.dep s≤B)
    (high:8*(1+(layerWeight old+cur.weight:Int))<AFShort.stock e.state)
    (zero:e.state.b=0∨0∈AFShort.debtOutputs e.state qs):u.b≤8:=by
  by_cases hb:8<u.b
  · obtain ⟨front,f,back,mid,a,b,heq,ha',hz,gf,hxf,hshort,ht,hlen,hpos,hcost⟩:=
      AFShort.zero_then_debt_gt8_witness h hg zero hb
    have totalPost:=AFShort.rawTrace_append ht post
    have eqRows:rows T s A=pre++(front++f::(back++tail)).map Raw.r:=by
      rw [rowsEq,heq];simp [List.append_assoc]
    have hcp:∃ tail':List Layer,cur.rows=front.map Raw.r++f.r::tail':=by
      rw [←hqs,heq,List.map_append];exact ⟨back.map Raw.r,rfl⟩
    have hcost':c=a+(fee f.r f.p f.x:Int)+cut (out f.r mid f.p f.x)+b:=hcost
    have zeroNew:=shortage_zero_actual vs ns va ha he old cur hpre hold hreal hcur ha' gf totalPost fin hcp eqRows opt
      (by change e.cost+a+(fee f.r f.p f.x:Int)+cut (out f.r mid f.p f.x)+(b+d)+T.dep s≤B;omega) high hshort
    rw [List.take_append_of_le_length hlen] at zeroNew
    have hp:AFShort.allDebtPositive mid (f::back.take 4):=by
      have heq:f::back=(f::back.take 4)++back.drop 4:=by simp [List.take_append_drop]
      have hz:=hpos;rw [heq] at hz;exact positive_prefix hz
    have impossible:(0:Int)<0:=(AFShort.debt_outputs_positive _ _).mp hp 0 zeroNew
    omega
  · omega

#print axioms positive_prefix
#print axioms high_unit_zero_exit

-- Window suffix after advancing one whole unit still fits the new
-- window (one of its six slots has simply been replaced).
theorem window_shift_prefix (cur:LayerUnit) (rest:List LayerUnit) {qs ps:List Raw}
    (hr:∀ u∈cur::rest,u.real)
    (he:qs.map Raw.r=cur.rows++ps.map Raw.r)
    (h:∃ tail,layerRows ((cur::rest).take 6)=qs.map Raw.r++tail):
    ∃ tail,layerRows (rest.take 6)=ps.map Raw.r++tail ∧ AFSelection.Actual.stationTotal ps≤6:=by
  obtain ⟨tail,hh⟩:=h
  change cur.rows++layerRows (rest.take 5)=qs.map Raw.r++tail at hh
  rw [he,List.append_assoc] at hh
  have hprefix:=List.append_cancel_left hh
  have heq:rest.take 6=rest.take 5++rest[5]?.toList:=by exact List.take_succ
  rw [heq,layerRows_append,hprefix]
  refine ⟨tail++layerRows (rest[5]?.toList),by simp [List.append_assoc],?_⟩
  have sum:=layer_station_sum_all (rest.take 5) (fun u hu=>hr u (by simp [List.mem_of_mem_take hu]))
  rw [hprefix,List.map_append] at sum
  have sums (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum:=by
    induction xs with
    | nil=>simp
    | cons q qs ih=>simp [ih,Nat.add_assoc]
  rw [sums] at sum
  have hlen:(rest.take 5).length≤5:=by rw [List.length_take];omega
  rw [stationTotal_map]
  omega

-- Actual contiguous station coordinates: only the initial row of each
-- Unit has canStop=1. This is exactly the makeRows/options station list.
def unitCoords (p:Int):List LayerUnit→List Int
  | []=>[]
  | u::us=>p::unitCoords (p+u.rows.length) us

def layerCoords (p:Int):List Layer→List Int
  | []=>[]
  | r::rs=>if 1≤r.canStop then p::layerCoords (p+1) rs else layerCoords (p+1) rs

theorem layerCoords_append (p:Int) (xs ys:List Layer):
    layerCoords p (xs++ys)=layerCoords p xs++layerCoords (p+xs.length) ys:=by
  induction xs generalizing p with
  | nil=>simp [layerCoords]
  | cons r rs ih=>
    simp only [List.cons_append,layerCoords,List.length_cons,Int.natCast_succ,ih]
    have he:p+1+(rs.length:Int)=p+((rs.length:Int)+1):=by omega
    rw [he]
    split <;> simp

theorem plain_coords (p:Int) (xs:List Layer) (h:∀ r∈xs,r.canStop=0):layerCoords p xs=[]:=by
  induction xs generalizing p with
  | nil=>rfl
  | cons r rs ih=>
    have hz:=h r (by simp)
    simp [layerCoords,hz,ih _ (fun r hr=>h r (by simp [hr]))]

theorem coords_real_units (p:Int) (us:List LayerUnit) (h:∀ u∈us,u.real):
    layerCoords p (layerRows us)=unitCoords p us:=by
  induction us generalizing p with
  | nil=>rfl
  | cons u us ih=>
    have hu:=h u (by simp)
    change layerCoords p (u.rows++layerRows us)=_
    rw [layerCoords_append,ih _ (fun u hu=>h u (by simp [hu]))]
    have head:layerCoords p u.rows=[p]:=by
      change layerCoords p (u.station::u.corridor)=[p]
      simp [layerCoords,hu.1,plain_coords (p+1) u.corridor (fun r hr=>(hu.2.2 r hr).1)]
    rw [head]
    rfl

theorem coords_picks (p:Int) (xs:List (Layer×Pick)):
    AFParkCoords.stationCoords p xs=layerCoords p (xs.map Prod.fst):=by
  induction xs generalizing p with
  | nil=>rfl
  | cons q qs ih=>cases q;simp [AFParkCoords.stationCoords,layerCoords,ih]

def lastCoord (p:Int):List LayerUnit→Int
  | []=>p
  | [_]=>p
  | u::v::us=>lastCoord (p+u.rows.length) (v::us)

theorem last_bounds (p:Int) (us:List LayerUnit):
    p≤lastCoord p us∧(∀ q∈unitCoords p us,p≤q∧q≤lastCoord p us)∧
      (us≠[]→lastCoord p us∈unitCoords p us):=by
  induction us generalizing p with
  | nil=>simp [lastCoord,unitCoords]
  | cons u us ih=>
    cases us with
    | nil=>simp [lastCoord,unitCoords]
    | cons v us=>
      have hh:=ih (p+u.rows.length)
      change p≤lastCoord (p+u.rows.length) (v::us)∧
        (∀ q∈p::unitCoords (p+u.rows.length) (v::us),p≤q∧q≤lastCoord (p+u.rows.length) (v::us))∧
        (_→lastCoord (p+u.rows.length) (v::us)∈p::unitCoords (p+u.rows.length) (v::us))
      refine ⟨by have :=hh.1;omega,?_,fun _=>List.mem_cons_of_mem _ (hh.2.2 (by simp))⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨by omega,by have :=hh.1;omega⟩
      · have hb:=hh.2.1 q hq
        exact ⟨by omega,hb.2⟩

theorem coords_gaps (p k:Int) (us:List LayerUnit)
    (h:∀ u∈us,(u.rows.length:Int)≤k-3):
    ∀ q∈unitCoords p us,q<lastCoord p us→
      ∃ q'∈unitCoords p us,q<q'∧q'≤q+k-3:=by
  induction us generalizing p with
  | nil=>simp [unitCoords]
  | cons u us ih=>
    cases us with
    | nil=>simp [unitCoords,lastCoord]
    | cons v us=>
      intro q hq hlast
      change q∈p::unitCoords (p+u.rows.length) (v::us) at hq
      change q<lastCoord (p+u.rows.length) (v::us) at hlast
      rcases List.mem_cons.mp hq with he|hm
      · subst q
        have hlen:(0:Int)<u.rows.length:=by simp [LayerUnit.rows]
        refine ⟨p+u.rows.length,by simp [unitCoords],by omega,?_⟩
        have hcap:=h u (by simp)
        omega
      · obtain ⟨z,hz,hlo,hhi⟩:=ih (p+u.rows.length) (fun u hu=>h u (by simp [hu])) q hm hlast
        exact ⟨z,List.mem_cons_of_mem _ hz,hlo,hhi⟩

theorem source_stations {us:List LayerUnit} {xs:List (Layer×Pick)} {k:Int}
    (hne:us≠[]) (hr:∀ u∈us,u.real) (hrows:xs.map Prod.fst=layerRows us)
    (hgap:∀ u∈us,(u.rows.length:Int)≤k-3):
    ∃ S:AFParkGreedy.Stations,S.pos=AFParkCoords.stationCoords 0 xs∧AFParkGreedy.noBigGap S k:=by
  have hb:=last_bounds 0 us
  have hz:0∈unitCoords 0 us:=by cases us <;> simp [unitCoords] at *
  let S:AFParkGreedy.Stations:=⟨unitCoords 0 us,lastCoord 0 us,hz,hb.2.2 hne,hb.2.1⟩
  have hcoord:=coords_picks 0 xs
  rw [hrows,coords_real_units _ _ hr] at hcoord
  exact ⟨S,hcoord.symm,coords_gaps _ _ _ hgap⟩

#print axioms window_shift_prefix
#print axioms coords_real_units
#print axioms source_stations

theorem source_stations_light {us:List LayerUnit} {xs:List (Layer×Pick)} {k:Int}
    (hne:us≠[]) (hr:∀ u∈us,u.real) (hrows:xs.map Prod.fst=layerRows us)
    (light:∀ u∈us,8*(u.weight:Int)<k):
    ∃ S:AFParkGreedy.Stations,S.pos=AFParkCoords.stationCoords 0 xs∧AFParkGreedy.noBigGap S k:=by
  apply source_stations hne hr hrows
  intro u hu
  have hh:=light u hu
  have hlen:u.rows.length≤u.weight:=by unfold LayerUnit.weight;omega
  have hpos:1≤u.rows.length:=by simp [LayerUnit.rows]
  omega

theorem source_sorted_rows {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) {xs:List Layer}
    (h:∀ r∈xs,r∈rows T s A):
    ∀ r∈xs,r.side.Pairwise (·≤·):=by
  intro r hr
  obtain ⟨j,hj,hdep,rfl⟩:=row_mem.mp (h r hr)
  exact (side_sorted vs va j).1

-- Concrete class of an interior/segment endpoint. Positive debt is
-- guaranteed by its actual nonempty saturated prefix and the
-- four-tier exact/virtual choice is determined by exit reason.
theorem block_exit_kind {us:List LayerUnit} {terminal:Layer} {j e:Nat}
    {t u:State} {xs:List (Layer×Pick)} {c d:Int} (h:AFFixed.SatRun t xs u c)
    (hne:xs≠[]) (exit:BlockExit us terminal j e u d):
    0<u.b∧(j=e∨(1≤u.b∧u.b≤32)∨(∃ hj:j<us.length,32<u.b∧UnitShort u us[j] (us.drop (j+1)) terminal d)):=by
  have hp:=saturated_nonempty_positive h hne
  refine ⟨hp,?_⟩
  rcases exit with he|low|⟨hj,sh⟩
  · exact .inl he
  · exact .inr (.inl ⟨by omega,low⟩)
  · by_cases hb:u.b≤32
    · exact .inr (.inl ⟨by omega,hb⟩)
    · exact .inr (.inr ⟨hj,by omega,sh⟩)

#print axioms source_stations_light
#print axioms source_sorted_rows
#print axioms block_exit_kind
end AFHighDispatch
