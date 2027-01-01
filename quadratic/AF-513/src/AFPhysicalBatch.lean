import AFSourceLayout
namespace AFPhysicalBatch
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFPrice AFPricePhysical AFParking
open AFSelection.Actual (Raw RawTrace)
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

def entry (x:Bridge.State):Entry:=⟨⟨x.a,x.l,x.b⟩,x.c⟩
def state (x:Entry):Bridge.State:=⟨x.state.a,x.state.l,x.state.b,x.cost⟩

theorem entry_state (x:Entry):entry (state x)=x:=by cases x with | mk v c=>cases v;rfl

-- Actual row site for a saturation Move. Its supplier count includes
-- the original center exactly once and a frontRows of sorted side whites.
def site (rs:List Layer) (d:Int) (u:Bridge.Move):Prop :=
  0≤d ∧ ∃ (r:Layer) (m:Nat), rs[d.toNat]?=some r ∧
    m≤r.side.length∧u.taken=r.realHole.toNat+m∧u.depth=(r.side.take m).sum∧
    mode u.park≤r.canStop∧r.terminal=false

def realPrefix (T:RootedTree) (s:Nat) (A:Holes) (pre rs:List Layer) (d:Int) (x:Bridge.State):Prop :=
  0≤d∧RealEntry T s A (pre++rs.take d.toNat) (entry x)

theorem physical_closed (T:RootedTree) (s:Nat) (A:Holes) (pre rs:List Layer):
    Bridge.Closed (site rs) (realPrefix T s A pre rs):=by
  intro d x u hx hu avail debt
  obtain ⟨hd,real⟩:=hx
  obtain ⟨_,r,m,hr,hm,htaken,hdepth,hstop,hterm⟩:=hu
  have valid:=AFMainLocal.real_entry_valid real
  let p:=zeroPick m
  let v:State:=⟨x.a,x.l,x.b⟩
  have hp:p.give=0:=rfl
  have hpm:p.m≤r.side.length:=hm
  have hpos:AFFixed.paid r p<v.b:=by
    change (r.realHole.toNat:Int)+m<x.b
    omega
  have ha:1+(mode u.park:Int)≤v.a:=by
    unfold Bridge.z at avail
    cases h:u.park <;> simp [h,mode,v] at avail ⊢ <;> omega
  have hvalid:Valid v:=valid
  obtain ⟨sat,ha',hb',hst⟩:=make_sat_step hvalid hp hpm hpos u.park ha hstop hterm
  let q:=repick p u.park
  let w:=out r v q (greedy r v q)
  have fee':(fee r q (greedy r v q):Int)=u.depth+4*Bridge.z u:=by
    have hfix:=(AFFixed.fixed_step r v q sat).2.2.1
    change (fee r q (greedy r v q):Int)=AFFixed.charge r q at hfix
    rw [hfix]
    unfold AFFixed.charge q p zeroPick repick Bridge.z
    cases h:u.park <;> simp [mode,h,hdepth] <;> omega
  have cut':cut w=x.a+x.l+(x.b-u.taken):=by
    have hh:=(AFFixed.fixed_step r v q sat).2.2.2
    change cut w=AFFixed.stock v+w.b at hh
    change AFFixed.stock w=AFFixed.stock v at hst
    change w.b=v.b-AFFixed.paid r p at hb'
    change w.b=x.b-((r.realHole.toNat:Int)+m) at hb'
    simp only [v,AFFixed.stock] at hh
    omega
  have aeq:w.a=Bridge.nextA (x.a+x.l) x.a u:=by
    change w.a=stepAvail (x.a+x.l) x.a u.park at ha'
    exact ha'
  have beq:w.b=x.b-u.taken:=by
    change w.b=x.b-((r.realHole.toNat:Int)+m) at hb'
    omega
  have leq:w.l=x.a+x.l-w.a:=by change w.a+w.l=x.a+x.l at hst;omega
  have hentry:=AFMainLocal.append_real_step real sat.legal
  have hdi:(d+1).toNat=d.toNat+1:=by omega
  obtain ⟨hi,heq⟩:=List.getElem?_eq_some.mp hr
  have htake:rs.take (d+1).toNat=rs.take d.toNat++[r]:=by
    rw [hdi,List.take_succ_eq_append_getElem hi,heq]
  refine ⟨by omega,?_⟩
  rw [htake,←List.append_assoc]
  have eq:entry (Bridge.advance x u)=⟨w,(entry x).cost+fee r q (greedy r v q)+cut w⟩:=by
    unfold Bridge.advance entry
    change (⟨⟨Bridge.nextA (x.a+x.l) x.a u,x.a+x.l-Bridge.nextA (x.a+x.l) x.a u,x.b-u.taken⟩,
      x.c+u.depth+4*Bridge.z u+(x.a+x.l)+(x.b-u.taken)⟩:Entry)=⟨w,x.c+fee r q (greedy r v q)+cut w⟩
    rw [←aeq,←beq,←leq,fee',cut']
    have hstate:(⟨w.a,w.l,w.b⟩:State)=w:=by cases w;rfl
    rw [hstate]
    congr 1
    omega
  rw [eq]
  exact hentry

theorem entry_real_zero {T:RootedTree} {s:Nat} {A:Holes} {pre rs:List Layer} {x:Bridge.State}
    (h:RealEntry T s A pre (entry x)):realPrefix T s A pre rs 0 x:=by
  exact ⟨by omega,by simpa using h⟩

-- First genuine connection to executable Rows.batch: actual write
-- membership + source-array proof + physical plan layout implies a
-- concrete original tree frontRows, not an abstract integer state.
theorem source_batch_real {T:RootedTree} {s:Nat} {A:Holes} {pre rs:List Layer}
    {b:Bridge.Batch} (arr:Bridge.Arrays b)
    (lay:Bridge.Layout b (site rs))
    (init:∀ j,j<b.m→RealEntry T s A pre (entry (b.f j)))
    {w:Bridge.Write} (hw:w∈Bridge.writes b):
    realPrefix T s A pre rs (b.ask w.src.1).d w.state:=by
  exact Bridge.reachable (Bridge.from_arrays arr) lay (physical_closed T s A pre rs)
    (fun j hj=>entry_real_zero (init j hj)) hw

theorem rows_batch_real {T:RootedTree} {s:Nat} {A:Holes} {pre rows:List Layer}
    {base:Bridge.Batch} {sl:Rows.Slice} {reqs:List Rows.Row}
    (ok:Rows.SliceOK sl) (col:Rows.Columns base) (mem:reqs∈Rows.calls (Rows.make sl) base)
    (lay:Bridge.Layout (Rows.assemble base reqs) (site rows))
    (init:∀ j,j<base.m→RealEntry T s A pre (entry (base.f j)))
    {w:Bridge.Write} (hw:w∈Bridge.writes (Rows.assemble base reqs)):
    realPrefix T s A pre rows ((Rows.assemble base reqs).ask w.src.1).d w.state:=
  source_batch_real (Rows.slice_arrays ok col mem).1 lay init hw

#print axioms physical_closed
#print axioms source_batch_real
#print axioms rows_batch_real

def move (r:Layer) (p:Pick) (z:Bool):Bridge.Move:=
  ⟨z,r.realHole.toNat+p.m,(r.side.take p.m).sum⟩

theorem extend_plan {rs suffix:List Layer} {k start a A d count bill t:Int}
    {xs:List (Layer×Pick)} {zs:List Bool}
    (p:Bridge.Plan (site rs) k start d a count bill t)
    (h:AvailPlan k a xs zs A) (hq:quota xs) (hd:0≤d)
    (loc:rs.drop d.toNat=xs.map Prod.fst++suffix):
    Bridge.Plan (site rs) k start (d+xs.length) A
      (count+AFFixed.totalPaid xs) (bill+baseFee d xs) (t+stopCount zs):=by
  induction h generalizing d count bill t suffix with
  | nil a=>simpa [AFFixed.totalPaid,baseFee,stopCount] using p
  | @cons a r pick park xs zs A hav hc ht tail ih=>
    let mv:=move r pick park
    have hrow:rs[d.toNat]?=some r:=by
      have he:=congrArg (fun (xs:List Layer)=>xs[0]?) loc
      simp [List.getElem?_drop] at he
      exact he
    have hsite:site rs d mv:=⟨hd,r,pick.m,hrow,(hq (r,pick) (by simp)).2,rfl,rfl,hc,ht⟩
    have hstock:1+Bridge.z mv≤a:=by
      cases park <;> simpa [Bridge.z,mv,move,mode] using hav
    have first:=Bridge.Plan.snoc mv p hsite hstock
    have hnext:Bridge.nextA k a mv=stepAvail k a park:=rfl
    rw [hnext] at first
    have hnextloc:rs.drop (d+1).toNat=xs.map Prod.fst++suffix:=by
      have eq:(d+1).toNat=d.toNat+1:=by omega
      rw [eq,←List.drop_drop,loc]
      rfl
    have hh:=ih first (fun q hmem=>hq q (by simp [hmem])) (by omega) hnextloc
    change Bridge.Plan (site rs) k start ((d+1)+xs.length) A
      ((count+mv.taken)+AFFixed.totalPaid xs) ((bill+d*mv.taken+mv.depth)+baseFee (d+1) xs)
      ((t+Bridge.z mv)+stopCount zs) at hh
    have hlen:d+(((r,pick)::xs).length:Int)=d+1+xs.length:=by simp;omega
    rw [hlen]
    have hpaid:(count+AFFixed.totalPaid ((r,pick)::xs))=(count+mv.taken)+AFFixed.totalPaid xs:=by
      simp [AFFixed.totalPaid,AFFixed.paid,mv,move]
      omega
    have hbill:bill+baseFee d ((r,pick)::xs)=(bill+d*mv.taken+mv.depth)+baseFee (d+1) xs:=by
      simp only [baseFee,mv,move,AFFixed.paid,Int.natCast_add]
      omega
    have hstop:t+stopCount (park::zs)=(t+Bridge.z mv)+stopCount zs:=by
      cases park <;> simp [stopCount,mode,mv,move,Bridge.z] <;> omega
    rwa [hpaid,hbill,hstop]

theorem plan_from_avail {rs frontRows:List Layer} {k a A:Int} {xs:List (Layer×Pick)} {zs:List Bool}
    (plan:AvailPlan k a xs zs A) (hq:quota xs)
    (loc:∃ suffix,rs=frontRows++suffix) (hrows:xs.map Prod.fst=frontRows):
    Bridge.Plan (site rs) k a xs.length A (AFFixed.totalPaid xs) (baseFee 0 xs) (stopCount zs):=by
  obtain ⟨suffix,he⟩:=loc
  have loc':rs.drop (0:Int).toNat=xs.map Prod.fst++suffix:=by simp [hrows,he]
  have pp:=extend_plan (Bridge.Plan.nil (site:=site rs) (k:=k) (start:=a)) plan hq (by omega) loc'
  simpa using pp

-- Request-level supplier and parking geometry. The price tables agree
-- with actual depth sums, and parking count admissibility yields the
-- established actual station reach; no Run conclusion appears here.
structure SourceReq (rs:List Layer) (park:Bridge.Parking) (r:Bridge.Req):Prop where
  len : 0≤r.d∧r.d.toNat≤rs.length
  priceLen : r.g=(priceList 0 (rs.take r.d.toNat)).length
  center : r.H=centerCount (rs.take r.d.toNat)
  centerCost : r.F=centerFee 0 (rs.take r.d.toNat)
  pricePrefix : ∀ m:Int,0≤m→m≤r.g→r.G m=AFProject.pref (priceList 0 (rs.take r.d.toNat)) m.toNat
  sorted : ∀ w∈rs.take r.d.toNat,w.side.Pairwise (·≤·)
  -- This is the remaining actual Parking::allowed/avail source correspondence.
  parking : ∀ a,2≤a→∀ t, Bridge.Permitted park r a t→
    ∀ xs:List (Layer×Pick),xs.map Prod.fst=rs.take r.d.toNat→
      ∃ zs,AvailPlan park.k a xs zs (Bridge.avail park r a t)∧stopCount zs=t

theorem layout_from_source {rs:List Layer} {b:Bridge.Batch}
    (src:∀ i,i<b.n→SourceReq rs b.park (b.ask i))
    (cols:∀ j,j<b.m→2≤(b.f j).a):
    Bridge.Layout b (site rs):=by
  intro i j hi hj m hm hmCap t permitted
  let r:=b.ask i
  let x:=b.f j
  have h:=src i hi
  let frontRows:=rs.take r.d.toNat
  have hmass:m.toNat≤(priceList 0 frontRows).length:=by rw [←h.priceLen];omega
  obtain ⟨xs,hxs,quota',hcnt,hfee⟩:=choose_supply 0 frontRows m.toNat h.sorted hmass
  obtain ⟨zs,hplan,hstop⟩:=h.parking x.a (cols j hj) t permitted xs hxs
  have loc:∃ suffix,rs=frontRows++suffix:=⟨rs.drop r.d.toNat,(List.take_append_drop _ _).symm⟩
  have pp:=plan_from_avail hplan quota' loc hxs
  have hlen:0≤r.d∧r.d.toNat≤rs.length:=h.len
  have hl:(xs.length:Int)=r.d:=by
    have hh:=congrArg List.length hxs
    rw [List.length_map] at hh
    have hp:frontRows.length=r.d.toNat:=by simp [frontRows,Nat.min_eq_left hlen.2]
    omega
  have paid:=total_paid_count xs
  rw [hxs,hcnt,←h.center] at paid
  have hcast:(m.toNat:Int)=m:=by omega
  rw [hcast] at paid
  have hcost:baseFee 0 xs=r.F+r.G m:=by rw [hfee,←h.centerCost,h.pricePrefix m hm hmCap]
  rw [hl,paid,hcost,hstop] at pp
  exact pp

#print axioms extend_plan
#print axioms plan_from_avail
#print axioms layout_from_source

open AFParkGreedy AFParkCoords AFSourceParking

-- Exact source correspondence for the precomputed parking table:
-- the array contains the finite global greedy sequence; row.last is
-- the actual preceding station. No parking plan or state conclusion is assumed.
structure ParkSource (rs:List Layer) (p:Bridge.Parking) (r:Bridge.Req) where
  localS : Stations
  globalS : Stations
  prefixOf : IsPrefix localS globalS
  kmin : 4≤p.k
  localGap : noBigGap localS p.k
  stationMatch : localS.pos=AFHighDispatch.layerCoords 0 (rs.take r.d.toNat)
  lastMatch : p.last (r.d-1)=localS.last
  sequence : ∀ a,2≤a→∀ j,j<(p.seq a).length→(p.seq a)[j]?=some (g globalS p.k a j)
  len : 0≤r.d∧r.d.toNat≤rs.length
  nonterminal : ∀ q∈rs.take r.d.toNat,q.terminal=false

theorem parking_permitted {rs:List Layer} {p:Bridge.Parking} {r:Bridge.Req} (src:ParkSource rs p r)
    (a:Int) (ha:2≤a) (t:Nat) (h:Bridge.Permitted p r a t)
    {xs:List (Layer×Pick)} (he:xs.map Prod.fst=rs.take r.d.toNat):
    ∃ zs,AvailPlan p.k a xs zs (Bridge.avail p r a t)∧stopCount zs=t:=by
  have permitted:=h.2.2.2 t h.1 (Nat.le_refl _)
  unfold Bridge.allowed at permitted
  have hallow:(t≤(p.seq a).length)∧(t≤1∨((p.seq a)[t-2]?).getD 0<p.last (r.d-1)):=by simpa using permitted
  have real:realCount src.localS p.k a t:=by
    apply (prefix_real_count src.localS src.globalS src.prefixOf p.k a (by have :=src.kmin;omega) ha t).1.mpr
    cases t with
    | zero=>trivial
    | succ t=>
      cases t with
      | zero=>trivial
      | succ j=>
        have hlen:j<(p.seq a).length:=by have :=hallow.1;omega
        have hs:=src.sequence a ha j hlen
        have hbr:((p.seq a)[j]?).getD 0<p.last (r.d-1):=by
          rcases hallow.2 with hh|hh
          · omega
          · change ((p.seq a)[j]?).getD 0<p.last (r.d-1) at hh
            exact hh
        rw [hs,src.lastMatch] at hbr
        exact hbr
  have code:Bridge.avail p r a t=codeAvail src.localS src.globalS p.k a r.d t:=by
    cases t with
    | zero=>rfl
    | succ j=>
      have hs:=src.sequence a ha j (by have :=hallow.1;omega)
      simp [Bridge.avail,codeAvail,hs,src.lastMatch]
  have equal:=code.trans (codeAvail_exact src.localS src.globalS src.prefixOf p.k a r.d (by have :=src.kmin;omega) ha t)
  have len:(xs.length:Int)=r.d:=by
    have heq:=congrArg List.length he
    rw [List.length_map,List.length_take,Nat.min_eq_left src.len.2] at heq
    have :=src.len.1
    omega
  have reach:r.d≤AFParkGreedy.reach src.localS p.k a t:=by
    have nn:=h.2.2.1
    rw [equal] at nn
    omega
  have hcoords:src.localS.pos=stationCoords 0 xs:=by
    rw [src.stationMatch,AFHighDispatch.coords_picks,he]
  obtain ⟨zs,hplan,hcount⟩:=greedy_actual_plan src.localS p.k a src.kmin ha src.localGap xs hcoords
    (fun q hq=>src.nonterminal q.1 (by rw [←he];exact List.mem_map.mpr ⟨q,hq,rfl⟩)) t real (by rwa [len])
  rw [len,←equal] at hplan
  exact ⟨zs,hplan,hcount⟩

#print axioms parking_permitted
end AFPhysicalBatch
