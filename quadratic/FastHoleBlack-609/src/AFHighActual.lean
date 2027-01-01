import AFReadyDispatch
namespace AFHighActual
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFPrice AFPricePhysical AFVirtualPhysical AFVirtualHandoff AFSelection.Actual
open AFPhysicalBatch AFParking AFParkGreedy
abbrev R:=Bridge.slope

-- Concrete source row fields needed by the old mathematical row theorem.
-- Each prefix equation is indexed only on the actual finite array domain.
structure RowMatch (r:Bridge.Req) (rs:List Layer) (W:List Int) :Prop where
  d:r.d=rs.length
  H:r.H=centerCount rs
  F:r.F=centerFee 0 rs
  gl:r.g=(priceList 0 rs).length
  gp:∀ x:Int,0≤x→x≤r.g→r.G x=AFProject.pref (priceList 0 rs) x.toNat
  wl:r.w=W.length
  wp:∀ x:Int,0≤x→x≤r.w→r.W x=AFProject.pref W x.toNat
  rank:∀ x:Bridge.State,Bridge.rank r x=(AFProject.mergeClamped (priceList 0 rs) W (Bridge.s r x)).w

theorem extended_prefix (G:Int→Int) (xs:List Int) {n:Nat} (hn:n=xs.length)
    (h:∀ x:Int,0≤x→x≤n→G x=AFProject.pref xs x.toNat) (x:Int):
    Bridge.price G n x=AFProject.price R xs x:=by
  unfold Bridge.price
  by_cases low:x<0
  · rw [Round2.ext_low (by omega) (by omega),AFProject.price_lo R xs x (by omega)]
    rw [h 0 (by omega) (by omega)]
    simp [AFProject.pref,R,Int.mul_neg,Int.neg_mul]
  · by_cases high:(n:Int)≤x
    · rw [Round2.ext_high (by omega) high,AFProject.price_hi R xs x (by omega)]
      rw [h n (by omega) (by omega)]
      rw [hn]
      simp
    · rw [Round2.ext_inside (by omega) (by omega),AFProject.price_inside R xs x (by omega) (by omega)]
      exact h x (by omega) (by omega)

theorem exact_score_match {r:Bridge.Req} {rs:List Layer} {W:List Int}
    (h:RowMatch r rs W) (exact:r.virt=false) (x:Bridge.State):
    Bridge.value r x=exactScore R rs r.u (entry x) ∧ Bridge.back r x=0:=by
  unfold Bridge.value Bridge.back Bridge.splitAt
  simp only [exact,Bool.false_eq_true,if_false,Prod.fst,Prod.snd]
  rw [extended_prefix r.G (priceList 0 rs) h.gl h.gp]
  simp [exactScore,AFPrice.mass,entry,h.H]

theorem virtual_score_match {r:Bridge.Req} {rs:List Layer} {W:List Int}
    (h:RowMatch r rs W) (virt:r.virt=true) (x:Bridge.State) (data:Bridge.Data r x)
    (Gsort:(priceList 0 rs).Pairwise (·≤·)) (Wsort:W.Pairwise (·≤·))
    (gb:∀ z∈priceList 0 rs,-R≤z∧z≤R) (wb:∀ z∈W,-R≤z∧z≤R):
    Bridge.value r x=virtualBase R (priceList 0 rs) W (centerCount rs) (Bridge.v r) (entry x) ∧
    Bridge.back r x=virtualBack R (priceList 0 rs) W (centerCount rs) (Bridge.v r) (entry x):=by
  have sEq:Bridge.s r x=x.b-centerCount rs-32:=by unfold Bridge.s;rw [h.H]
  unfold Bridge.value Bridge.back Bridge.splitAt virtualBase virtualBack AFProject.project
  simp only [virt,if_true,entry]
  rw [←sEq,h.rank]
  let k:Nat:=(AFProject.mergeClamped (priceList 0 rs) W (Bridge.s r x)).w
  change x.c+(if k≥Bridge.v r then (Bridge.price r.G r.g (Bridge.s r x-Bridge.v r),0) else
      (Bridge.price r.U (r.g+r.w) (Bridge.s r x)-r.W (Bridge.v r),Bridge.v r-k)).1=
      x.c+(if Bridge.v r≤k then (AFProject.price R (priceList 0 rs) (Bridge.s r x-Bridge.v r),0) else
      (AFProject.mergedPrice R (priceList 0 rs) W (Bridge.s r x)-AFProject.pref W (Bridge.v r),Bridge.v r-k)).1 ∧
    (if k≥Bridge.v r then (Bridge.price r.G r.g (Bridge.s r x-Bridge.v r),0) else
      (Bridge.price r.U (r.g+r.w) (Bridge.s r x)-r.W (Bridge.v r),Bridge.v r-k)).2=
      (if Bridge.v r≤k then (AFProject.price R (priceList 0 rs) (Bridge.s r x-Bridge.v r),0) else
      (AFProject.mergedPrice R (priceList 0 rs) W (Bridge.s r x)-AFProject.pref W (Bridge.v r),Bridge.v r-k)).2
  by_cases large:Bridge.v r≤k
  · simp only [large,if_true]
    rw [extended_prefix r.G (priceList 0 rs) h.gl h.gp]
    exact ⟨rfl,True.intro⟩
  · simp only [large,if_false]
    obtain ⟨_,merge⟩:=data.merged virt
    have mergeEq:Bridge.price r.U (r.g+r.w) (Bridge.s r x)=
      AFProject.splitCost R (priceList 0 rs) W (Bridge.s r x) k:=by
      rw [merge,h.rank]
      unfold Audit.Projection.cost AFProject.splitCost
      rw [extended_prefix r.G (priceList 0 rs) h.gl h.gp,extended_prefix r.W W h.wl h.wp]
    have mm:AFProject.mergedPrice R (priceList 0 rs) W (Bridge.s r x)=
      AFProject.splitCost R (priceList 0 rs) W (Bridge.s r x) k:=
      (AFProject.mergedPrice_neighbours R (priceList 0 rs) W (by decide) gb wb Gsort Wsort (Bridge.s r x)).2.1
    have pw:r.W (Bridge.v r)=AFProject.pref W (Bridge.v r):=by
      rw [h.wp _ (by omega) (by have :=data.size;omega)]
      simp
    rw [mergeEq,←mm,pw]
    exact ⟨rfl,True.intro⟩
#print axioms extended_prefix
#print axioms exact_score_match
#print axioms virtual_score_match

def entries (b:Bridge.Batch):List Entry:=(List.range b.m).map (fun j=>entry (b.f j))
def emitted (b:Bridge.Batch) (i:Nat):List Entry:=
  ((Bridge.selected b).calls.filter fun p=>p.1==i).map fun p=>entry (b.f p.2)

theorem actual_select_four {b:Bridge.Batch} (arrays:Bridge.Arrays b) (i:Nat) (hi:i<b.n) (hm:0<b.m)
    (score:Entry→Int) (eq:∀ j,j<b.m→Bridge.value (b.ask i) (b.f j)=score (entry (b.f j))):
    SelectFour (entries b) (emitted b i) score:=by
  let A:=Bridge.matrix b
  let p:=Bridge.priority b
  have sw:=Bridge.sweep_ok (fun _=>true) (fun j=>-A i j) b.m
  obtain ⟨j,hj,jmin⟩:∃ j,j<b.m∧∀ k,k<b.m→A i j≤A i k:=by
    cases e:Bridge.sweep (fun _=>true) (fun j=>-A i j) b.m with
    | none=>rw [e] at sw;have z:=sw 0 hm;contradiction
    | some j=>
      rw [e] at sw
      obtain ⟨jm,_,win⟩:=sw
      exact ⟨j,jm,fun k hk=>by have h: -A i k≤-A i j:=(win k hk rfl).1;omega⟩
  have mEq:∀ j,j<b.m→A i j=score (entry (b.f j)):=by intro j hj;change Bridge.matrix b i j=_;rw [Bridge.cell hi hj,eq j hj]
  refine ⟨entry (b.f j),List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,?_,?_⟩
  · intro e he
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he
    have klt:=List.mem_range.mp hk
    rw [←mEq j hj,←mEq k klt]
    exact jmin k klt
  · intro δ hδ
    have sel:=Bridge.selection (Bridge.from_arrays arrays)
    obtain ⟨k,km,top⟩:=sel.cover i δ hi (by omega) hm
    have klt:k<b.m:=top.1
    refine ⟨entry (b.f k),List.mem_map.mpr ⟨(i,k),List.mem_filter.mpr ⟨km,by simp⟩,rfl⟩,
      List.mem_map.mpr ⟨k,List.mem_range.mpr klt,rfl⟩,?_,?_⟩
    · rw [←mEq k klt,←mEq j hj]
      exact top.2.1 j hj
    · intro f hf hc
      obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hf
      have hlt:=List.mem_range.mp hl
      rw [←mEq l hlt,←mEq j hj] at hc
      have near:Bridge.Near A b.m i δ l:=by
        intro t ht
        have le:=jmin t ht
        omega
      exact (top.2.2 l hlt near).1
#print axioms actual_select_four

theorem actual_push_mem {b:Bridge.Batch} {i j t:Nat}
    (sel:(i,j)∈(Bridge.selected b).calls)
    (fit:Bridge.Fits b.park (b.ask i) (b.f j))
    (permit:Bridge.Permitted b.park (b.ask i) (b.f j).a t):
    Bridge.push b (i,j) t∈Bridge.writes b:=by
  rw [(Bridge.frame_order b).2]
  exact List.mem_flatMap.mpr ⟨(i,j),sel,((Bridge.callback_spec b (i,j)).2 _).mpr ⟨fit,t,permit,rfl⟩⟩

-- A real witness satisfying the selected row's physical stop schedule leads
-- to a callback whose state is the same and whose price is at most the witness.
-- Source array match, parking feasibility and chosen back are explicit.
theorem actual_write_of_sat {b:Bridge.Batch} {i j:Nat} {rs:List Layer} {W:List Int}
    (hm:RowMatch (b.ask i) rs W) (selected:(i,j)∈(Bridge.selected b).calls)
    {w:State} {ys:List (Layer×Pick)} {c:Int}
    (tr:AFFixed.SatRun (entry (b.f j)).state ys w c)
    (rows:ys.map Prod.fst=rs)
    (sort:∀ r∈rs,r.side.Pairwise (·≤·))
    (stockEq:b.park.k=(b.f j).a+(b.f j).l)
    (debt:w.b=(b.ask i).u-Bridge.back (b.ask i) (b.f j))
    (capB:w.b≤(b.ask i).holes) (capK:AFPrice.stock w≤(b.ask i).tasks)
    (permit:Bridge.Permitted b.park (b.ask i) (b.f j).a (stopCount (oldModes ys)))
    (avail:w.a=Bridge.avail b.park (b.ask i) (b.f j).a (stopCount (oldModes ys))):
    ∃ z∈Bridge.writes b,z.src=(i,j)∧z.dst=b.l+(b.ask i).i∧
      (entry z.state).state=w∧(entry z.state).cost≤(entry (b.f j)).cost+c:=by
  let r:=b.ask i
  let x:=b.f j
  let t:=stopCount (oldModes ys)
  let z:=Bridge.push b (i,j) t
  have massEq:=old_mass_eq tr (entry x).cost
  have amount:Bridge.amount r x (Bridge.back r x)=(sideCount ys:Int):=by
    change x.b-r.H-(r.u-Bridge.back r x)=sideCount ys
    rw [hm.H,←rows,←debt]
    exact massEq
  have lc:=quota_count_cap 0 ys (sat_quota tr)
  rw [rows,←hm.gl] at lc
  change sideCount ys≤r.g at lc
  have valid:Bridge.valid r x (Bridge.back r x):=by
    unfold Bridge.valid
    rw [amount]
    omega
  have fixed:AFPrice.stock w=AFPrice.stock (entry x).state:=(AFFixed.fixed_prefix _ _ _ _ tr).1
  have stockW:AFPrice.stock w=b.park.k:=by
    rw [fixed]
    exact stockEq.symm
  have fit:Bridge.Fits b.park r x:=by
    unfold Bridge.Fits
    exact ⟨valid,by rw [←debt];exact capB,by rw [←stockW];exact capK⟩
  refine ⟨z,actual_push_mem selected fit permit,rfl,rfl,?_,?_⟩
  · change (⟨Bridge.avail b.park r x.a t,b.park.k-Bridge.avail b.park r x.a t,r.u-Bridge.back r x⟩:State)=w
    apply AFStation.state_ext
    · exact avail.symm
    · change b.park.k-Bridge.avail b.park r x.a t=w.l
      change b.park.k-Bridge.avail b.park (b.ask i) (b.f j).a (stopCount (oldModes ys))=w.l
      rw [←avail]
      have eq:b.park.k=w.a+w.l:=stockW.symm
      omega
    · exact debt.symm
  · change Bridge.realCost r x+4*t≤x.c+c
    have fc:=sat_original_cost tr
    rw [show ys.length=rs.length from by have e:=congrArg List.length rows;simpa using e] at fc
    have lower:=supply_lower 0 ys (sat_quota tr) (by rwa [rows])
    rw [rows] at lower
    unfold Bridge.realCost
    have hp:r.G (Bridge.amount r x (Bridge.back r x))=AFProject.pref (priceList 0 rs) (sideCount ys):=by
      rw [amount]
      have le:(sideCount ys:Int)≤(b.ask i).g:=by exact_mod_cast lc
      change (b.ask i).G (sideCount ys)=_
      rw [hm.gp _ (by omega) le]
      simp
    change x.c+r.d*(x.a+x.l+(r.u-Bridge.back r x))+r.F+r.G (Bridge.amount r x (Bridge.back r x))+4*(t:Int)≤x.c+c
    rw [hp]
    have hd:r.d=rs.length:=hm.d
    have hf:r.F=centerFee 0 rs:=hm.F
    have hdebt:r.u-Bridge.back r x=w.b:=debt.symm
    have hstock:x.a+x.l=b.park.k:=stockEq.symm
    rw [hd,hf,hdebt,hstock]
    change c=(rs.length:Int)*(AFPrice.stock (entry x).state+w.b)+baseFee 0 ys+4*(t:Int) at fc
    have fstock:AFPrice.stock (entry x).state=b.park.k:=stockEq.symm
    rw [fstock] at fc
    omega
#print axioms actual_push_mem
#print axioms actual_write_of_sat
end AFHighActual
