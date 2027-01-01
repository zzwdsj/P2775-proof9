import AFProgressNormalize
import TreeCapacity
namespace AFZeroSmall
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical AFMain AFProgress AFProgressNormalize

-- Actual source geometry assumption: the trace ending at this cut can
-- be split after the eight preceding full units. The current unit comes
-- from the actual future row grouping. No greediness of the old trace is
-- assumed; only the new continuation is re-greedified.
def Window8 (pre:List Layer) (threshold:Int):Prop :=
  ∀ qs:List Raw,qs.map Raw.r=pre →
    ∃ (before:List Raw) (old:List AFUnit.Unit) (cur:AFUnit.Unit),
      qs=before++AFUnit.allRows old∧old.length=8∧
      (∀ U∈old++[cur],U.real)∧
      threshold=8*(1+(AFUnit.allWeight (old++[cur]):Int))

theorem real_high_locked {T:RootedTree} {s B:Nat} {A:Holes} {pre rest:List Layer}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {e:Entry} {r:Layer} {n threshold:Int}
    (he:RealEntry T s A pre e) (g:Run e.state (r::rest) n)
    (hc:1≤r.canStop) (ht:r.terminal=false)
    (hrows:rows T s A=pre++r::rest)
    (hopt:AFGlobal.PhysicalOpt T s A B)
    (hbudget:e.cost+n+T.dep s≤B) (geo:Window8 pre threshold)
    (high:threshold<e.state.a+e.state.l):1≤e.state.l:=by
  have hv:=AFMainLocal.real_entry_valid he
  obtain ⟨m,hm,gg⟩:=greedy_complete g hv (by simp [Dom])
  have full:=greedy_sound gg
  obtain ⟨nphys,hs,hphys⟩:=physical_from_real_entry vs ns va ha hrows he full
  have minCost:=hopt nphys hs
  have eq:(B:Int)=e.cost+m+T.dep s:=by omega
  obtain ⟨t,P,qs,c,ho,hq,htr,hcost⟩:=he
  obtain ⟨before,old,cur,hqs,hold,hreal,hT⟩:=geo qs hq
  rw [hqs] at htr hq
  obtain ⟨v,a,b,hpre,hleft,hfee⟩:=AFSelection.Actual.raw_split htr
  have nonneg:=AFSaturation.run_cost_nonneg (AFShort.rawTrace_append_run htr full)
  let f:Nat:=(a+b+m).toNat
  have hf:(f:Int)=a+b+m:=by dsimp [f];omega
  have bEq:B=P+f+T.dep s:=by omega
  have hphysopt:AFGlobal.PhysicalOpt T s A (P+f+T.dep s):=by rw [←bEq];exact hopt
  have hstock:8*(1+(AFUnit.allWeight (old++[cur]):Int))<AFShort.stock e.state:=by
    rw [←hT];exact high
  have hrows':rows T s A=before.map Raw.r++((AFUnit.allRows old).map Raw.r++r::rest):=by
    rw [hrows,←hq];simp [List.map_append,List.append_assoc]
  cases gg with
  | @cons t' r' p rs d legal suffix=>
    have h:=AFUnit.high_unit_entry_locked vs ns va ha t ho old cur hold hreal
      hpre hleft hstock legal (greedy_sound suffix) hc ht rfl hrows' hphysopt
    exact h (by change a+(b+(fee r p (greedy r e.state p):Int)+P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r e.state p (greedy r e.state p))+d)=(f:Int);omega)

#print axioms real_high_locked

-- Source-tree unit independent of choices; split any raw trace by exact
-- row sequence rather than requiring it to equal some fixed greedy trace.
structure LayerUnit where
  station : Layer
  corridor : List Layer
def LayerUnit.rows (u:LayerUnit):List Layer:=u.station::u.corridor
def LayerUnit.weight (u:LayerUnit):Nat:=u.rows.length+u.station.side.length
def LayerUnit.real (u:LayerUnit):Prop:=u.station.canStop=1∧u.station.terminal=false∧
  ∀ r∈u.corridor,r.canStop=0∧r.terminal=false∧r.side=[]
def layerRows (us:List LayerUnit):List Layer:=(us.map LayerUnit.rows).flatten
def layerWeight (us:List LayerUnit):Nat:=(us.map LayerUnit.weight).sum

theorem map_raw_split {qs:List Raw} {pre post:List Layer} (h:qs.map Raw.r=pre++post):
    ∃ xs ys,qs=xs++ys∧xs.map Raw.r=pre∧ys.map Raw.r=post:=by
  induction pre generalizing qs with
  | nil=>exact ⟨[],qs,rfl,rfl,h⟩
  | cons r pre ih=>
    cases qs with
    | nil=>simp at h
    | cons q qs=>
      have hq:=List.cons.inj h
      obtain ⟨xs,ys,he,hx,hy⟩:=ih hq.2
      exact ⟨q::xs,ys,by simp [he],by simp [hq.1,hx],hy⟩

def liftUnit (u:LayerUnit):AFUnit.Unit :=
  ⟨⟨u.station,⟨0,0,0,0,0⟩,0⟩,u.corridor.map (fun r=>⟨r,⟨0,0,0,0,0⟩,0⟩)⟩
theorem lift_real (u:LayerUnit) (h:u.real):(liftUnit u).real:=by
  refine ⟨h.1,h.2.1,?_⟩
  intro q hq
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hq
  exact h.2.2 r hr
theorem lift_weight (u:LayerUnit):(liftUnit u).w=u.weight:=by simp [AFUnit.Unit.w,AFUnit.Unit.rows,LayerUnit.weight,LayerUnit.rows,liftUnit]

theorem actual_unit_split (us:List LayerUnit) (qs:List Raw)
    (h:qs.map Raw.r=layerRows us) (hv:∀ u∈us,u.real):
    ∃ old:List AFUnit.Unit,AFUnit.allRows old=qs∧old.length=us.length∧AFUnit.allWeight old=layerWeight us∧
      ∀ u∈old,u.real:=by
  induction us generalizing qs with
  | nil=>
    have eq:qs=[]:=by simpa [layerRows] using h
    subst qs
    exact ⟨[],rfl,rfl,rfl,by simp⟩
  | cons u us ih=>
    have he:qs.map Raw.r=u.rows++layerRows us:=by simpa [layerRows] using h
    obtain ⟨pref,suff,eq,hpre,hsuff⟩:=map_raw_split he
    cases pref with
    | nil=>simp [LayerUnit.rows] at hpre
    | cons q qr=>
      have heq:q.r=u.station:=(List.cons.inj hpre).1
      have hrest:qr.map Raw.r=u.corridor:=(List.cons.inj hpre).2
      let w:AFUnit.Unit:=⟨q,qr⟩
      have hw:w.real:=by
        have hu:=hv u (by simp)
        refine ⟨by simpa [w,heq] using hu.1,by simpa [w,heq] using hu.2.1,?_⟩
        intro p hp
        have hh:p.r∈u.corridor:=by rw [←hrest];exact List.mem_map.mpr ⟨p,hp,rfl⟩
        exact hu.2.2 p.r hh
      have weight:w.w=u.weight:=by
        have hh:=congrArg List.length hrest
        simp at hh
        simp [w,AFUnit.Unit.w,AFUnit.Unit.rows,LayerUnit.weight,LayerUnit.rows,heq,hh]
      obtain ⟨old,hrows,hlen,hweight,hreal⟩:=ih suff hsuff (fun z hz=>hv z (by simp [hz]))
      refine ⟨w::old,?_,by simpa using hlen,?_,?_⟩
      · simp [AFUnit.allRows,AFUnit.Unit.rows,w] at hrows ⊢
        rw [hrows,eq];rfl
      · simp [AFUnit.allWeight,layerWeight] at hweight ⊢
        rw [weight,hweight]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hw
        · exact hreal _ hz

theorem window8_from_layers (pre before:List Layer) (old:List LayerUnit) (cur:LayerUnit)
    (he:pre=before++layerRows old) (hold:old.length=8) (hreal:∀ u∈old,u.real) (hc:cur.real):
    Window8 pre (8*(1+(layerWeight old+cur.weight:Int))) := by
  intro qs hq
  rw [he] at hq
  obtain ⟨xs,ys,hxy,hxs,hys⟩:=map_raw_split hq
  obtain ⟨old',hrows,hlen,hweight,hreal'⟩:=actual_unit_split old ys hys hreal
  refine ⟨xs,old',liftUnit cur,by rw [hrows,hxy],by omega,?_,?_⟩
  · intro U hU
    rcases List.mem_append.mp hU with hh|hh
    · exact hreal' _ hh
    · have h:=List.mem_singleton.mp hh
      subst U
      exact lift_real cur hc
  · rw [AFUnit.weight_snoc,hweight,lift_weight]
    push_cast
    omega

#print axioms map_raw_split
#print axioms actual_unit_split
#print axioms window8_from_layers

theorem zero_small_from_source {T:RootedTree} {s B i:Nat} {A:Holes} {C:Cuts} {P:Policy}
    (hrows:C.rows=rows T s A)
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (opt:AFGlobal.PhysicalOpt T s A B)
    (geo:Window8 (C.pre i) (P.threshold i))
    (hcut:∃ r rest,C.post i=r::rest∧1≤r.canStop∧r.terminal=false):
    ZeroSmall T s A C P i B:=by
  intro e good hz
  obtain ⟨r,rs,eq,hs,ht⟩:=hcut
  obtain ⟨⟨_,he⟩,n,g,hcost⟩:=good
  change e.state.l=0 at hz
  change Run e.state (C.post i) n at g
  rw [eq] at g
  have hrow:rows T s A=C.pre i++r::rs:=by rw [←eq,C.split,hrows]
  change e.state.a+e.state.l≤P.threshold i
  by_cases high:P.threshold i<e.state.a+e.state.l
  · have locked:=real_high_locked vs ns va ha he g hs ht hrow opt hcost geo high
    change 1≤e.state.l at locked
    omega
  · omega

#print axioms zero_small_from_source

-- Actual unit construction, separating a leading corridor from
-- the list of (station, following corridor) blocks, terminal excluded.
def Plain (r:Layer):Prop:=r.canStop=0∧r.terminal=false∧r.side=[]
def NonterminalSource (r:Layer):Prop:=
  r.canStop≤1∧r.terminal=false∧(r.canStop=0→r.side=[])

def groupUnits : List Layer→List Layer×List LayerUnit
  | []=>([],[])
  | r::rs=>
    let (leading,units):=groupUnits rs
    if r.canStop=0 then (r::leading,units)
    else ([],⟨r,leading⟩::units)

theorem group_units_ok (rs:List Layer) (h:∀ r∈rs,NonterminalSource r):
    let (leading,us):=groupUnits rs
    leading++layerRows us=rs∧(∀ r∈leading,Plain r)∧(∀ u∈us,u.real):=by
  induction rs with
  | nil=>simp [groupUnits,layerRows]
  | cons r rs ih=>
    have hr:=h r (by simp)
    generalize heq:groupUnits rs=pair at *
    rcases pair with ⟨leading,us⟩
    have htail:=ih (fun r hr=>h r (by simp [hr]))
    change leading++layerRows us=rs ∧ (∀ r∈leading,Plain r) ∧ (∀ u∈us,u.real) at htail
    unfold groupUnits
    rw [heq]
    by_cases hz:r.canStop=0
    · simp only [hz,if_pos]
      change (r::leading)++layerRows us=r::rs ∧ (∀ q∈r::leading,Plain q) ∧ (∀ u∈us,u.real)
      refine ⟨by simp [htail.1],?_,htail.2.2⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨hz,hr.2.1,hr.2.2 hz⟩
      · exact htail.2.1 q hq
    · simp only [hz,if_false]
      change []++layerRows (⟨r,leading⟩::us)=r::rs ∧ (∀ q∈([]:List Layer),Plain q) ∧ (∀ u∈(⟨r,leading⟩::us),u.real)
      refine ⟨?_,by simp,?_⟩
      · simp [layerRows,LayerUnit.rows] at htail ⊢
        rw [htail.1]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · refine ⟨?_,hr.2.1,htail.2.1⟩
          change r.canStop=1
          have :=hr.1
          omega
        · exact htail.2.2 u hu

def sourceNonterminal (T:RootedTree) (s:Nat) (A:Holes):List Layer :=
  (List.range' 1 (T.dep s-1)).map (row T s A)

theorem source_nonterminal_ok {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A):
    ∀ r∈sourceNonterminal T s A,NonterminalSource r:=by
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have hb:=List.mem_range'_1.mp hj
  have hj':j<T.dep s:=by omega
  have hterm:(row T s A j).terminal=false:=by simp [row,show j≠T.dep s by omega]
  refine ⟨?_,hterm,fun hs=>AFUnit.ordinary_row_no_side vs va hs hterm⟩
  change (if j<T.dep s∧0<branchCount T s j then 1 else 0)≤1
  split <;> omega

theorem source_rows_split {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root):
    rows T s A=sourceNonterminal T s A++[row T s A (T.dep s)] := by
  have h:=T.depth_step s vs ns
  have hd:T.dep s=(T.dep s-1)+1:=by omega
  unfold rows sourceNonterminal
  rw [show List.range' 1 (T.dep s)=List.range' 1 (T.dep s-1)++[T.dep s] by
    calc
      _ = List.range' 1 ((T.dep s-1)+1) := congrArg (List.range' 1 ·) hd
      _ = _ := by rw [List.range'_concat];congr 2;omega]
  simp

#print axioms group_units_ok
#print axioms source_nonterminal_ok
#print axioms source_rows_split

theorem layerRows_append (xs ys:List LayerUnit):layerRows (xs++ys)=layerRows xs++layerRows ys:=by
  induction xs with
  | nil=>rfl
  | cons u xs ih=>simp [layerRows,List.append_assoc]
theorem layerWeight_append (xs ys:List LayerUnit):layerWeight (xs++ys)=layerWeight xs+layerWeight ys:=by
  induction xs with
  | nil=>simp [layerWeight]
  | cons u xs ih=>simp [layerWeight] at ih ⊢;omega

def thresholdAt (n:Nat) (us:List LayerUnit) (i:Nat):Int:=
  if i<8 then n else 8*(1+(layerWeight ((us.take (i+1)).drop (i-8)):Int))

def beforeAt (leading:List Layer) (us:List LayerUnit) (i:Nat):List Layer :=
  leading++layerRows (us.take i)
def afterAt (us:List LayerUnit) (terminal:Layer) (i:Nat):List Layer :=
  layerRows (us.drop i)++[terminal]

theorem cut_partition (leading:List Layer) (us:List LayerUnit) (terminal:Layer) (i:Nat):
    beforeAt leading us i++afterAt us terminal i=leading++layerRows us++[terminal]:=by
  unfold beforeAt afterAt
  have h:=layerRows_append (us.take i) (us.drop i)
  rw [List.take_append_drop] at h
  rw [h]
  simp [List.append_assoc]

theorem threshold_window {n i:Nat} {us:List LayerUnit} (hi:i<us.length) (hn:8≤i):
    let old:=(us.take i).drop (i-8)
    let cur:=us[i]
    old.length=8∧thresholdAt n us i=8*(1+(layerWeight old+cur.weight:Int)):=by
  dsimp
  have hl:(us.take i).length=i:=by simp [List.length_take,Nat.min_eq_left (by omega : i≤us.length)]
  constructor
  · rw [List.length_drop,hl];omega
  · unfold thresholdAt
    rw [if_neg (by omega : ¬i<8),List.take_succ_eq_append_getElem hi,
      List.drop_append_of_le_length (by rw [hl];omega),layerWeight_append]
    change 8*(1+(↑(layerWeight ((us.take i).drop (i-8))+(us[i]).weight+0):Int))=_
    omega

theorem actual_window_at (leading:List Layer) {n i:Nat} {us:List LayerUnit}
    (hreal:∀ u∈us,u.real) (hi:i<us.length) (hn:8≤i):
    Window8 (beforeAt leading us i) (thresholdAt n us i):=by
  let old:=(us.take i).drop (i-8)
  let pre:=leading++layerRows ((us.take i).take (i-8))
  have hl:old.length=8:=(threshold_window (n:=n) hi hn).1
  have he:beforeAt leading us i=pre++layerRows old:=by
    unfold beforeAt pre old
    have h:=layerRows_append ((us.take i).take (i-8)) ((us.take i).drop (i-8))
    rw [List.take_append_drop] at h
    rw [h]
    simp [List.append_assoc]
  have hr:∀ u∈old,u.real:=fun u hu=>hreal u (List.mem_of_mem_take (List.mem_of_mem_drop hu))
  rw [(threshold_window (n:=n) hi hn).2]
  exact window8_from_layers _ pre old us[i] he hl hr (hreal _ (List.getElem_mem hi))

theorem actual_after_station {us:List LayerUnit} {terminal:Layer} {i:Nat}
    (hi:i<us.length) (hreal:∀ u∈us,u.real):
    ∃ r rest,afterAt us terminal i=r::rest∧1≤r.canStop∧r.terminal=false:=by
  let u:=us[i]
  have hu:=hreal u (List.getElem_mem hi)
  refine ⟨u.station,u.corridor++layerRows (us.drop (i+1))++[terminal],?_,by rw [hu.1];omega,hu.2.1⟩
  unfold afterAt
  have he:us.drop i=u::us.drop (i+1):=List.drop_eq_getElem_cons hi
  rw [he]
  change u.rows++layerRows (us.drop (i+1))++[terminal]=_
  simp [LayerUnit.rows,List.append_assoc]

#print axioms layerRows_append
#print axioms cut_partition
#print axioms threshold_window
#print axioms actual_window_at
#print axioms actual_after_station

-- This cap holds for ANY feasible real remainder, independent of C++
-- store filtering: each outstanding release consumes at least one future
-- target, and the stock can decrease by at most one plus stop per row.
theorem run_stock_capacity {e:State} {rs:List Layer} {c:Int} (h:Run e rs c):
    e.a+e.l≤(rs.map targets).sum:=by
  induction h with
  | nil hfin=>obtain ⟨ha,hl,hb⟩:=hfin;simp [ha,hl]
  | @cons t r p x rs n g tail ih=>
    have hpark:=g.parking
    have hu:=g.use
    have hbit:=g.bit
    have nonneg:0≤max 0 (balance r t p x):=by omega
    change (t.a-x+(if p.stop=1 then t.l else 0)+max 0 (balance r t p x))+
      ((p.y:Int)+(if p.stop=1 then 0 else t.l))≤(rs.map targets).sum at ih
    change t.a+t.l≤(↑(targets r+(rs.map targets).sum):Int)
    rw [show targets r=1+r.canStop from rfl]
    split at ih <;> omega

theorem good_stock_cap {T:RootedTree} {s B i:Nat} {A:Holes} {C:Cuts} {e:Entry}
    (hrows:C.rows=rows T s A) (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (h:Good T s A C B (i,e)):
    e.state.a+e.state.l≤T.vertices.length:=by
  obtain ⟨_,c,g,_⟩:=h
  have cap:=run_stock_capacity g
  have ht:((rows T s A).map targets).sum<T.vertices.length:=(P2775Temporal.Scan.capacity_totals vs va).1
  have sum_append (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum:=by
    induction xs with
    | nil=>simp
    | cons x xs ih=>simp [ih,Nat.add_assoc]
  rw [←hrows,←C.split i,List.map_append,sum_append] at ht
  have hcap: e.state.a+e.state.l≤((C.post i).map targets).sum:=cap
  omega

theorem zero_small_first8 {T:RootedTree} {s B i:Nat} {A:Holes} {C:Cuts} {P:Policy}
    (hrows:C.rows=rows T s A) (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (ht:P.threshold i≥T.vertices.length):
    ZeroSmall T s A C P i B:=by
  intro e good hz
  have hh:=good_stock_cap hrows vs va good
  change e.state.a+e.state.l≤P.threshold i
  omega

theorem zero_small_all_stations {T:RootedTree} {s B i j:Nat} {A:Holes} {C:Cuts} {P:Policy}
    (hrows:C.rows=rows T s A)
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (opt:AFGlobal.PhysicalOpt T s A B)
    (leading:List Layer) (us:List LayerUnit) (terminal:Layer)
    (hr:∀ u∈us,u.real) (hj:j<us.length)
    (pre:C.pre i=beforeAt leading us j) (post:C.post i=afterAt us terminal j)
    (ht:P.threshold i=thresholdAt T.vertices.length us j):
    ZeroSmall T s A C P i B:=by
  by_cases early:j<8
  · apply zero_small_first8 hrows vs va
    rw [ht,thresholdAt,if_pos early]
    omega
  · have geo:Window8 (C.pre i) (P.threshold i):=by
      rw [pre,ht]
      exact actual_window_at leading hr hj (by omega)
    have cut:∃ r rest,C.post i=r::rest∧1≤r.canStop∧r.terminal=false:=by
      rw [post];exact actual_after_station hj hr
    exact zero_small_from_source hrows vs ns va ha opt geo cut

#print axioms run_stock_capacity
#print axioms good_stock_cap
#print axioms zero_small_first8
#print axioms zero_small_all_stations
end AFZeroSmall
