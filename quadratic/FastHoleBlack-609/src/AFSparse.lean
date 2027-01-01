import AFPhysicalTerminal
import Extension
import Selector
import Interface
namespace AFSparse
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
abbrev Label:=P2775Temporal.AFBridge.Label
def emptyCurve:CurveRecord:=⟨0,0,0,0,0⟩
def item (r:CurveRun) (j:Nat):CurveRecord:=(r.items[j]?).getD r.first
theorem item_exact (r:CurveRun) {j:Nat} (hj:j<r.items.length):r.items[j]?=some (item r j):=by
  rw [List.getElem?_eq_getElem hj]
  simp [item,List.getElem?_eq_getElem hj]
theorem item_mem (r:CurveRun) {j:Nat} (hj:j<r.items.length):item r j∈r.items:=List.mem_of_getElem? (item_exact r hj)
theorem item_clamp (r:CurveRun) (j:Nat):item r (min j (r.items.length-1))∈r.items:=by
  apply item_mem
  have h:r.items.length>0:=by simp [CurveRun.items]
  omega

def col (r:CurveRun) (j:Nat):CurveRecord:=item r (min j (r.items.length-1))
theorem col_exact (r:CurveRun) {j:Nat} (hj:j<r.items.length):col r j=item r j:=by
  unfold col
  rw [Nat.min_eq_left (by omega)]
theorem col_mem (r:CurveRun) (j:Nat):col r j∈r.items:=item_clamp r j
theorem col_sorted (r:CurveRun) (h:r.items.Pairwise fun a b=>a.shift≤b.shift):
    ∀ i j:Nat,i≤j→(col r i).shift≤(col r j).shift:=by
  intro i j hi
  let I:=min i (r.items.length-1)
  let J:=min j (r.items.length-1)
  have pos:r.items.length>0:=by simp [CurveRun.items]
  have ij:I≤J:=by dsimp [I,J];omega
  have hai:I<r.items.length:=by dsimp [I];omega
  have haj:J<r.items.length:=by dsimp [J];omega
  change (item r I).shift≤(item r J).shift
  by_cases eq:I=J
  · rw [eq];exact Int.le_refl _
  · have hlt:I<J:=by omega
    have p:=List.pairwise_iff_getElem.mp h I J hai haj hlt
    simpa [item,List.getElem?_eq_getElem hai,List.getElem?_eq_getElem haj] using p

def row (g:BatchGroup) (i:Nat):Int:=groupLow g+i
def mat (pref:Int→Int) (R:Int) (r:CurveRun) (g:BatchGroup):Audit.Matrix:=
  Round2.batch pref g.A g.B R (row g) (fun j=>(col r j).shift) (fun j=>(col r j).base)
def actual (pref:Int→Int) (R:Int):SelectorRule:=
  fun r g=>
    let A:=mat pref R r g
    let p:Round2.Priority:=fun j=>(col r j).priority
    let n:=groupWidth g
    let m:=r.items.length
    if g.tag<5 then
      if m≤3∨n≤2 then (List.range n).flatMap fun i=>(Bridge.rowLoop (Bridge.smallWin A p m i) i 1).2
      else (List.range n).filterMap fun i=>((Round2.minima A n m).out[i]?).map (fun j=>(i,j))
    else (Bridge.dispatch A p n m).calls

structure RowKernel (pref:Int→Int) (R:Int) (r:CurveRun) (g:BatchGroup):Prop where
  kernel:Round2.KernelOn pref g.A g.B R
  span:Round2.Span pref g.A g.B R (fun j=>(col r j).base) r.items.length

def feasible (r:CurveRun) (g:BatchGroup) (i j:Nat):Prop:=
  j<r.items.length∧g.A≤row g i-(col r j).shift∧row g i-(col r j).shift≤g.B
def score (pref:Int→Int) (r:CurveRun) (g:BatchGroup) (i j:Nat):Int:=
  (col r j).base+pref (row g i-(col r j).shift)
theorem row_score_eq {pref:Int→Int} {R:Int} {r:CurveRun} {g:BatchGroup} {i j:Nat}
    (h:feasible r g i j):mat pref R r g i j=score pref r g i j:=by
  unfold mat Round2.batch score
  rw [Round2.ext_inside h.2.1 h.2.2]

-- Every original feasible entry either has a true selected dominance witness,
-- or a selected legal minimum with >=4 cheaper cost. Invalid extensions can
-- never win any of the four bands when a feasible source exists.
theorem select_cover (pref:Int→Int) (R:Int) (r:CurveRun) (g:BatchGroup)
    (rk:RowKernel pref R r g)
    (sort:r.items.Pairwise fun a b=>a.shift≤b.shift)
    (i j:Nat) (hi:i<groupWidth g) (hj:feasible r g i j)
    (single:g.tag<5→∀ b,feasible r g i b→(col r b).priority=(col r j).priority):
    ∃ v,(i,v)∈actual pref R r g∧feasible r g i v∧
      ((score pref r g i v≤score pref r g i j ∧ (col r j).priority≤(col r v).priority)∨
       score pref r g i v+4≤score pref r g i j):=by
  let n:=groupWidth g
  let m:=r.items.length
  have hn:0<n:=by omega
  have hm:0<m:=by simp [m,CurveRun.items]
  have monge:Audit.Monge (mat pref R r g):=
    Round2.batch_monge rk.kernel (by intro i j h;unfold row;omega) (col_sorted r sort)
  let A:=mat pref R r g
  let p:Round2.Priority:=fun j=>(col r j).priority
  let t:=Round2.prepare A n m
  have htable:Round2.TableSpec A n m t:=Round2.prepare_ok monge hn hm
  have hsel:Round2.FourSpec A p n m (Round2.selectFour A p n m):=Round2.select_ok monge p hn hm
  have hjm:j<m:=hj.1
  have diff:0≤t.D i j:=(htable.row i hi).2 j hjm
  rw [htable.diff] at diff
  have obtainMin:∃ v,v<m∧A i v=t.lo i:=by
    obtain ⟨v,hv,he⟩:∃ v,v<m∧t.D i v=0:=(htable.row i hi).1
    rw [htable.diff] at he
    exact ⟨v,hv,by omega⟩
  obtain ⟨v,hvm,hvmin⟩:=obtainMin
  by_cases small:g.tag<5
  · have mincall:∃ b,b<m∧(i,b)∈actual pref R r g∧A i b≤A i j:=by
      by_cases sm:m≤3∨n≤2
      · have sw:=Bridge.smallWin_ok sm hm A p i
        have rows:=Bridge.row_ok (P:=Bridge.Top A p n m i) (Bridge.smallWin_ok sm hm A p i) i 1
        obtain ⟨b,bm,top⟩:=rows.2.2.1 0 (by decide)
        have bmem:(i,b)∈actual pref R r g:=by
          unfold actual
          dsimp only
          rw [if_pos small,if_pos sm]
          exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,bm⟩
        have near:=top.2.1 j hjm
        exact ⟨b,top.1,bmem,by omega⟩
      · have minima:=(Round2.minima_ok (Round2.rect_of_monge monge n m) hm).1
        have il:i<(Round2.minima A n m).out.length:=by rw [minima.1];omega
        let b:Nat:=(Round2.minima A n m).out[i]
        have hb:(Round2.minima A n m).out[i]?=some b:=List.getElem?_eq_getElem il
        have best:=minima.row i b hb
        have hb':b<m:=best.1
        have hbmin:A i b≤A i j:=by simpa using (best.2 j hjm).1
        have bm:(i,b)∈actual pref R r g:=by
          unfold actual
          dsimp only
          rw [if_pos small,if_neg sm]
          exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,by rw [hb];rfl⟩
        exact ⟨b,hb',bm,hbmin⟩
    obtain ⟨b,hb',bm,hbmin⟩:=mincall
    have leg:Round2.Legal g.A g.B (row g) (fun j=>(col r j).shift) i b:=by
      by_cases yes:Round2.Legal g.A g.B (row g) (fun j=>(col r j).shift) i b
      · exact yes
      · have e:=Round2.invalid_gap (x:=row g) (shift:=fun j=>(col r j).shift) rk.kernel rk.span hjm hb' (show Round2.Legal g.A g.B (row g) (fun j=>(col r j).shift) i j from hj.2) yes
        change A i j+3<A i b at e
        omega
    have bf:feasible r g i b:=⟨hb',leg⟩
    refine ⟨b,bm,bf,.inl ⟨?_,?_⟩⟩
    · rw [←row_score_eq (R:=R) bf,←row_score_eq (R:=R) hj]
      exact hbmin
    · rw [single small b bf]
      exact Int.le_refl _
  have choose (z:Nat) (hz:z<4):
    ∃ b,(i,b)∈actual pref R r g∧feasible r g i b∧A i b≤t.lo i+z∧
      (∀ w,w<m→A i w≤t.lo i+z→p w≤p b):=by
    have actualSpec:=Bridge.dispatch_ok (n:=n) (m:=m) p (fun _ _=>monge)
    obtain ⟨b,bm,win⟩:=actualSpec.cover i z hi hz hm
    have hbm:b<m:=win.1
    have near':A i b≤t.lo i+z:=by
      have e:A i b≤A i v+z:=win.2.1 v hvm
      omega
    have near:A i b≤A i j+3:=by omega
    have leg:Round2.Legal g.A g.B (row g) (fun j=>(col r j).shift) i b:=by
      by_cases yes:Round2.Legal g.A g.B (row g) (fun j=>(col r j).shift) i b
      · exact yes
      · have e:=Round2.invalid_gap (x:=row g) (shift:=fun j=>(col r j).shift) rk.kernel rk.span hjm hbm (show Round2.Legal g.A g.B (row g) (fun j=>(col r j).shift) i j from hj.2) yes
        change A i j+3<A i b at e
        omega
    have bm':(i,b)∈actual pref R r g:=by unfold actual;dsimp only;rw [if_neg small];exact bm
    have pri:∀ w,w<m→A i w≤t.lo i+z→p w≤p b:=by
      intro w hw hwc
      have nearW:Bridge.Near A m i z w:=by
        intro u hu
        have nn:0≤t.D i u:=(htable.row i hi).2 u hu
        rw [htable.diff] at nn
        omega
      exact (win.2.2 w hw nearW).1
    exact ⟨b,bm',⟨hbm,leg⟩,near',pri⟩
  by_cases close:A i j≤t.lo i+3
  · let z:Nat:=(A i j-t.lo i).toNat
    have hz:z<4:=by dsimp [z];omega
    obtain ⟨b,bm,bf,bc,bp⟩:=choose z hz
    have hc:A i j≤t.lo i+z:=by dsimp [z];omega
    have pri:=bp j hjm hc
    refine ⟨b,bm,bf,.inl ⟨?_,pri⟩⟩
    rw [←row_score_eq (R:=R) bf,←row_score_eq (R:=R) hj]
    dsimp [A,z] at *
    omega
  · obtain ⟨b,bm,bf,bc,bp⟩:=choose 0 (by decide)
    refine ⟨b,bm,bf,.inr ?_⟩
    rw [←row_score_eq (R:=R) bf,←row_score_eq (R:=R) hj]
    dsimp [A] at *
    omega
#print axioms select_cover
theorem pick_actual {pref:Int→Int} {R:Int} {mode:BatchMode} {holes tasks B:Nat}
    {xs:List CurveRecord} {r:CurveRun} (hr:r∈actualRuns xs)
    {i j:Nat} (hi:i<groupWidth (makeBatchGroup mode holes tasks B r))
    (hcall:(i,j)∈actual pref R r (makeBatchGroup mode holes tasks B r))
    (hf:feasible r (makeBatchGroup mode holes tasks B r) i j):
    PickedCurve.mk (col r j) (row (makeBatchGroup mode holes tasks B r) i)∈
      batchPicks mode holes tasks B xs (actual pref R):=by
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,List.mem_filterMap.mpr ⟨(i,j),hcall,?_⟩⟩
  unfold pickOne
  simp only [hi,if_true]
  rw [item_exact r hf.1,←col_exact r hf.1]
  change (if (makeBatchGroup mode holes tasks B r).A≤row (makeBatchGroup mode holes tasks B r) i-(col r j).shift ∧
    row (makeBatchGroup mode holes tasks B r) i-(col r j).shift≤(makeBatchGroup mode holes tasks B r).B then
    some (PickedCurve.mk (col r j) (row (makeBatchGroup mode holes tasks B r) i)) else none)=some (PickedCurve.mk (col r j) (row (makeBatchGroup mode holes tasks B r) i))
  rw [if_pos hf.2]

theorem source_run {xs:List CurveRecord} (c:CurveRecord) (h:c∈xs):
    ∃ r∈actualRuns xs,∃ j:Nat,r.items[j]?=some c:=by
  have sorted:c∈sortedCurves xs:=(radix_lex_member _ _ _ _).2 h
  rw [←(actual_runs_exact xs).covers] at sorted
  obtain ⟨r,hr,hc⟩:=List.mem_flatMap.mp sorted
  obtain ⟨j,hj⟩:=List.mem_iff_getElem?.mp hc
  exact ⟨r,hr,j,hj⟩

theorem source_row {r:CurveRun} {g:BatchGroup}
    (gs:r.items.Pairwise fun a b=>a.shift≤b.shift)
    (gf:g.firstShift=r.first.shift) (gl:g.lastShift=r.last.shift)
    {c:CurveRecord} (hc:c∈r.items) {x:Int} (hx:g.low≤x∧x≤g.high)
    (hf:g.A≤x-c.shift∧x-c.shift≤g.B):
    ∃ i,i<groupWidth g∧row g i=x:=by
  have left:r.first.shift≤c.shift:=by
    rcases List.mem_cons.mp hc with eq|m
    · rw [eq];exact Int.le_refl _
    · exact (List.pairwise_cons.mp gs).1 c m
  have right:c.shift≤r.last.shift:=by
    cases r with
    | mk first rest=>
      cases rest with
      | nil=>
        have e:c=first:=by simpa [CurveRun.items] using hc
        subst c
        simp [CurveRun.last]
      | cons z zs=>
        have gf':CurveRun.items ⟨first,z::zs⟩=first::z::zs:=rfl
        have lmem:CurveRun.last ⟨first,z::zs⟩∈first::z::zs:=curve_run_last_mem _
        have hlast:(first::z::zs).getLast?=some (CurveRun.last ⟨first,z::zs⟩):=by
          simp [CurveRun.last]
          cases hz:(z::zs).getLast? with
          | none=>simp at hz
          | some w=>simp [hz]
        obtain ⟨i,hi⟩:=List.mem_iff_getElem?.mp hc
        change (first::z::zs)[i]?=some c at hi
        have il:i<(first::z::zs).length:=List.getElem?_eq_some_iff.mp hi |>.choose
        have la:(first::z::zs)[(first::z::zs).length-1]?=some (CurveRun.last ⟨first,z::zs⟩):=by
          rw [←List.getLast?_eq_getElem?]
          exact hlast
        by_cases eq:i=(first::z::zs).length-1
        · rw [eq,la] at hi
          have e:=Option.some.inj hi
          rw [e]
          exact Int.le_refl _
        · have jj:(first::z::zs).length-1<(first::z::zs).length:=by simp
          have p:=List.pairwise_iff_getElem.mp gs i ((first::z::zs).length-1) il jj (by omega)
          rw [List.getElem?_eq_getElem il] at hi
          rw [List.getElem?_eq_getElem jj] at la
          have ce:=Option.some.inj hi
          have de:=Option.some.inj la
          change (first::z::zs)[i].shift≤(first::z::zs)[(first::z::zs).length-1].shift at p
          rw [ce,de] at p
          exact p
  have low:groupLow g≤x:=by unfold groupLow;omega
  have high:x≤groupHigh g:=by unfold groupHigh;omega
  let i:Nat:=(x-groupLow g).toNat
  refine ⟨i,?_,?_⟩
  · unfold groupWidth denseWidth
    change i<(groupHigh g+1-groupLow g).toNat
    dsimp [i]
    omega
  · unfold row i
    omega
#print axioms pick_actual
#print axioms source_run
#print axioms source_row
def groupOf (mode:BatchMode) (holes tasks B:Nat) (c:CurveRecord):BatchGroup:=
  makeBatchGroup mode holes tasks B ⟨c,[]⟩

def inDomain (mode:BatchMode) (holes tasks B:Nat) (c:CurveRecord) (x:Int):Prop:=
  let g:=groupOf mode holes tasks B c
  g.low≤x∧x≤g.high∧g.A≤x-c.shift∧x-c.shift≤g.B

theorem same_group {mode:BatchMode} {holes tasks B:Nat} {r:CurveRun} {c:CurveRecord}
    (hf:c.fixed=r.first.fixed) (ht:c.tag=r.first.tag):
    let a:=groupOf mode holes tasks B c
    let b:=makeBatchGroup mode holes tasks B r
    a.low=b.low∧a.high=b.high∧a.A=b.A∧a.B=b.B:=by
  simp [groupOf,makeBatchGroup,hf,ht]

theorem send_fixed {mode:BatchMode} {pref:Int→Int} {c d:CurveRecord} {x:Int}
    (hf:c.fixed=d.fixed):key (curveSend mode pref d x).v=key (curveSend mode pref c x).v ∧ (curveSend mode pref d x).v.b=(curveSend mode pref c x).v.b:=by
  cases mode <;> simp [curveSend,key,hf] <;> omega

theorem send_cost {mode:BatchMode} {pref:Int→Int} {c d:CurveRecord} {x:Int}
    (hf:c.fixed=d.fixed) (h:c.base+pref (x-c.shift)≤d.base+pref (x-d.shift)):
    (curveSend mode pref c x).c≤(curveSend mode pref d x).c:=by
  cases mode <;> simp [curveSend,hf] <;> omega
theorem send_gap {mode:BatchMode} {pref:Int→Int} {c d:CurveRecord} {x:Int}
    (hf:c.fixed=d.fixed) (h:c.base+pref (x-c.shift)+4≤d.base+pref (x-d.shift)):
    (curveSend mode pref c x).c+4≤(curveSend mode pref d x).c:=by
  cases mode <;> simp [curveSend,hf] <;> omega
theorem send_dom {mode:BatchMode} {pref:Int→Int} {c d:CurveRecord} {x:Int}
    (hf:c.fixed=d.fixed) (hp:d.priority≤c.priority):
    Dom (curveSend mode pref c x).v (curveSend mode pref d x).v:=by
  cases mode <;> simp [curveSend,Dom,P2775Temporal.AFBridge.net,hf] <;> omega

theorem sparse_cover (pref:Int→Int) (R:Int) (mode:BatchMode) (holes tasks B n:Nat)
    (xs:List CurveRecord) (cap:curveCap n xs)
    (kernel:∀ r∈actualRuns xs,RowKernel pref R r (makeBatchGroup mode holes tasks B r))
    (single:∀ r∈actualRuns xs,∀ i j,i<groupWidth (makeBatchGroup mode holes tasks B r)→feasible r (makeBatchGroup mode holes tasks B r) i j→
      (makeBatchGroup mode holes tasks B r).tag<5→∀ b,feasible r (makeBatchGroup mode holes tasks B r) i b→(col r b).priority=(col r j).priority)
    (c:CurveRecord) (hc:c∈xs) (x:Int) (hx:inDomain mode holes tasks B c x):
    ∃ w∈batchLabels mode holes tasks B xs (actual pref R) pref,
      (∃ d∈xs,d.fixed=c.fixed∧d.tag=c.tag∧inDomain mode holes tasks B d x∧w=curveSend mode pref d x) ∧
      (key w.v=key (curveSend mode pref c x).v ∧ w.v.b=(curveSend mode pref c x).v.b) ∧
      ((Dom w.v (curveSend mode pref c x).v∧w.c≤(curveSend mode pref c x).c)∨
        w.c+4≤(curveSend mode pref c x).c):=by
  obtain ⟨r,rm,j,hj⟩:=source_run c hc
  let g:=makeBatchGroup mode holes tasks B r
  have spec:=actual_runs_exact xs
  have cm:c∈r.items:=List.mem_of_getElem? hj
  have cf:=spec.keys r rm c cm
  have fcap:=cap r.first (run_item_source xs r rm r.first (by simp [CurveRun.items]))
  have ccap:=cap c hc
  have eq:c.fixed=r.first.fixed∧c.tag=r.first.tag:=by
    unfold CurveRun.key CurveRecord.code at cf
    omega
  have group:=same_group (mode:=mode) (holes:=holes) (tasks:=tasks) (B:=B) eq.1 eq.2
  have hx':g.low≤x∧x≤g.high∧g.A≤x-c.shift∧x-c.shift≤g.B:=by
    dsimp only [inDomain] at hx group
    rw [group.1,group.2.1,group.2.2.1,group.2.2.2] at hx
    exact hx
  have sort: r.items.Pairwise fun a b=>a.shift≤b.shift:=(spec.shifts r rm).2
  obtain ⟨i,hi,hei⟩:=source_row sort (show g.firstShift=r.first.shift from rfl) (show g.lastShift=r.last.shift from rfl) cm ⟨hx'.1,hx'.2.1⟩ hx'.2.2
  have hjm:j<r.items.length:=(List.getElem?_eq_some_iff.mp hj).choose
  have colj:col r j=c:=by
    rw [col_exact r hjm]
    simp [item,hj]
  have feas:feasible r g i j:=by unfold feasible;rw [hei,colj];exact ⟨hjm,hx'.2.2⟩
  obtain ⟨v,hv,hfeas,hcover⟩:=select_cover pref R r g (kernel r rm) sort i j hi feas (single r rm i j hi feas)
  have pick:=pick_actual (mode:=mode) (holes:=holes) (tasks:=tasks) (B:=B) rm hi hv hfeas
  let w:=curveSend mode pref (col r v) x
  have hw:w∈batchLabels mode holes tasks B xs (actual pref R) pref:=by
    unfold batchLabels
    exact List.mem_map.mpr ⟨_,pick,by change curveSend mode pref (col r v) (row g i)=w;rw [hei]⟩
  have dcap:=cap (col r v) (run_item_source xs r rm _ (col_mem r v))
  have code:=spec.keys r rm (col r v) (col_mem r v)
  have same:(col r v).fixed=c.fixed:=by
    unfold CurveRun.key CurveRecord.code at code
    omega
  have dtag:(col r v).tag=c.tag:=by
    unfold CurveRun.key CurveRecord.code at code
    omega
  have ds:=run_item_source xs r rm _ (col_mem r v)
  have dom:inDomain mode holes tasks B (col r v) x:=by
    have gg:=same_group (mode:=mode) (holes:=holes) (tasks:=tasks) (B:=B) (r:=r) (same.trans eq.1) (dtag.trans eq.2)
    dsimp only [inDomain] at *
    rw [gg.1,gg.2.1,gg.2.2.1,gg.2.2.2]
    exact ⟨hx'.1,hx'.2.1,by simpa [hei] using hfeas.2⟩
  refine ⟨w,hw,⟨_,ds,same,dtag,dom,rfl⟩,send_fixed same.symm,?_⟩
  rcases hcover with ⟨cheap,pri⟩|gap
  · unfold score at cheap
    rw [hei,colj] at cheap
    rw [colj] at pri
    exact .inl ⟨send_dom same pri,send_cost same cheap⟩
  · unfold score at gap
    rw [hei,colj] at gap
    exact .inr (send_gap same gap)
#print axioms sparse_cover
-- A boundary category fixes the actual priority; only middle groups may
-- contain distinct priorities. In release mode 5+first means a>=2 and l>=3.
def Profile (mode:BatchMode) (c:CurveRecord) (x:Int):Prop:=
  let v:=(curveSend mode (fun _=>0) c x).v
  (c.tag<5→c.tag=categoryInt v.a v.l)∧(5≤c.tag→Middle v)∧
    Valid v

theorem profile_state {mode:BatchMode} {c:CurveRecord} {x:Int} (pref:Int→Int):
    (curveSend mode pref c x).v=(curveSend mode (fun _=>0) c x).v:=by cases mode <;> rfl

theorem tag_boundary_profile {a l a' l':Int} (ha:0≤a) (hl:0≤l) (ha':0≤a') (hl':0≤l')
    (key:a+l=a'+l') (h:categoryInt a l=categoryInt a' l') (small:categoryInt a l<5):
    a=a'∧l=l':=by
  unfold categoryInt at *
  repeat' first | split at h | split at small | omega

theorem profile_same {mode:BatchMode} {pref:Int→Int} {c d:CurveRecord} {x:Int}
    (h:Profile mode c x) (g:Profile mode d x) (eq:c.tag=d.tag) (hf:c.fixed=d.fixed):
    (curveSend mode pref c x).v=(curveSend mode pref d x).v∨
      Middle (curveSend mode pref c x).v∧Middle (curveSend mode pref d x).v:=by
  let a:=(curveSend mode pref c x).v
  let b:=(curveSend mode pref d x).v
  have ae:=profile_state (mode:=mode) (c:=c) (x:=x) pref
  have be:=profile_state (mode:=mode) (c:=d) (x:=x) pref
  have he:=send_fixed (mode:=mode) (pref:=pref) (x:=x) hf
  change key b=key a∧b.b=a.b at he
  dsimp only [Profile] at h g
  rw [←ae] at h
  rw [←be] at g
  by_cases small:c.tag<5
  · have sa:=h.1 small
    have sb:=g.1 (by omega)
    have ke:=he.1
    unfold key at ke
    have e:=tag_boundary_profile h.2.2.1 h.2.2.2.1 g.2.2.1 g.2.2.2.1 ke.symm (by omega) (by omega)
    left
    change a=b
    have hba:a.b=b.b:=he.2.symm
    change a.a=b.a∧a.l=b.l at e
    generalize ha:a=A at e hba ⊢
    generalize hb:b=B at e hba ⊢
    cases A;cases B
    exact State.mk.injEq _ _ _ _ _ _ |>.mpr ⟨e.1,e.2,hba⟩
  · exact .inr ⟨h.2.1 (by omega),g.2.1 (by omega)⟩
#print axioms profile_same

theorem sparse_profile_cover (pref:Int→Int) (R:Int) (mode:BatchMode) (holes tasks B n:Nat)
    (xs:List CurveRecord) (cap:curveCap n xs)
    (kernel:∀ r∈actualRuns xs,RowKernel pref R r (makeBatchGroup mode holes tasks B r))
    (prof:∀ c∈xs,∀ x,inDomain mode holes tasks B c x→Profile mode c x)
    (c:CurveRecord) (hc:c∈xs) (x:Int) (hx:inDomain mode holes tasks B c x):
    ∃ w∈batchLabels mode holes tasks B xs (actual pref R) pref,
      (Dom w.v (curveSend mode pref c x).v∧w.c≤(curveSend mode pref c x).c)∨
      (Middle w.v∧Middle (curveSend mode pref c x).v∧key w.v=key (curveSend mode pref c x).v∧
       w.v.b=(curveSend mode pref c x).v.b∧w.c+4≤(curveSend mode pref c x).c):=by
  have single:∀ r∈actualRuns xs,∀ i j,i<groupWidth (makeBatchGroup mode holes tasks B r)→feasible r (makeBatchGroup mode holes tasks B r) i j→
      (makeBatchGroup mode holes tasks B r).tag<5→∀ b,feasible r (makeBatchGroup mode holes tasks B r) i b→(col r b).priority=(col r j).priority:=by
    intro r rm i j hi hj small b hb
    let g:=makeBatchGroup mode holes tasks B r
    have jb:∀ h,feasible r g i h→(col r h).fixed=r.first.fixed∧(col r h).tag=r.first.tag∧
        inDomain mode holes tasks B (col r h) (row g i):=by
      intro h hfeas
      have spec:=actual_runs_exact xs
      have cm:=col_mem r h
      have cc:=cap _ (run_item_source xs r rm _ cm)
      have fcap:=cap r.first (run_item_source xs r rm r.first (by simp [CurveRun.items]))
      have code:=spec.keys r rm _ cm
      unfold CurveRun.key CurveRecord.code at code
      have eq:(col r h).fixed=r.first.fixed∧(col r h).tag=r.first.tag:=by omega
      have gr:=same_group (mode:=mode) (holes:=holes) (tasks:=tasks) (B:=B) eq.1 eq.2
      refine ⟨eq.1,eq.2,?_⟩
      dsimp only [inDomain,groupOf] 
      change (groupOf mode holes tasks B (col r h)).low≤row g i∧
        row g i≤(groupOf mode holes tasks B (col r h)).high∧
        (groupOf mode holes tasks B (col r h)).A≤row g i-(col r h).shift∧
        row g i-(col r h).shift≤(groupOf mode holes tasks B (col r h)).B
      rw [gr.1,gr.2.1,gr.2.2.1,gr.2.2.2]
      have hh:groupHigh g≥row g i:=by
        change i<(groupHigh g+1-groupLow g).toNat at hi
        unfold row
        omega
      have hl:groupLow g≤row g i:=by unfold row;omega
      change g.low≤row g i∧row g i≤g.high∧g.A≤row g i-(col r h).shift∧row g i-(col r h).shift≤g.B
      unfold groupLow at hl
      unfold groupHigh at hh
      exact ⟨by omega,by omega,hfeas.2⟩
    obtain ⟨bf,bt,bd⟩:=jb b hb
    obtain ⟨jf,jt,jd⟩:=jb j hj
    have bc:=prof _ (run_item_source xs r rm _ (col_mem r b)) _ bd
    have jc:=prof _ (run_item_source xs r rm _ (col_mem r j)) _ jd
    rcases profile_same (pref:=pref) bc jc (bt.trans jt.symm) (bf.trans jf.symm) with same|mid
    · have eq:=congrArg (fun (v:State)=>v.a) same
      cases mode <;> simp [curveSend] at eq <;> omega
    · dsimp only [Profile] at bc
      have sb:(col r b).tag<5:=by
        change r.first.tag<5 at small
        omega
      have pr:=bc.1 sb
      rw [←profile_state (pref:=pref)] at pr
      unfold Middle at mid
      unfold categoryInt at pr
      repeat' first | omega | split at pr
  obtain ⟨w,hw,⟨d,dm,df,dt,dom,rfl⟩,⟨k,b⟩,cover⟩:=sparse_cover pref R mode holes tasks B n xs cap kernel single c hc x hx
  refine ⟨_,hw,?_⟩
  rcases cover with h|gap
  · exact .inl h
  · rcases profile_same (pref:=pref) (prof d dm x dom) (prof c hc x hx) dt df with eq|mid
    · exact .inl ⟨by rw [eq];exact ⟨Int.le_refl _,Int.le_refl _,rfl⟩,by omega⟩
    · exact .inr ⟨mid.1,mid.2,k,b,gap⟩
#print axioms sparse_profile_cover
end AFSparse
