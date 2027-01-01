import AFHighSource
namespace AFHighClass
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical AFMain AFProgress AFZeroSmall AFHighSource
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

def UnitSaturated (e:State) (cur:LayerUnit) (tail:List Layer) (n:Int):Prop:=
  ∃ xs w c d,xs.map Prod.fst=cur.rows∧AFFixed.SatRun e xs w c∧Run w tail d∧c+d=n
def UnitShort (e:State) (cur:LayerUnit) (rest:List LayerUnit) (terminal:Layer) (n:Int):Prop:=
  ∃ qs tail w z k,qs.map Raw.r++tail=cur.rows++layerRows rest++[terminal]∧
    RawTrace e qs w z∧w.b=0∧AFSelection.Actual.stationTotal qs≤6∧
    (∃ rest',layerRows ((cur::rest).take 6)=qs.map Raw.r++rest')∧
    Run w tail k∧z+k=n

-- Actual §3 high-stock unit: either it is fully saturated (same inventory,
-- positive debt every cut), or there is a legal short zero-ending trace
-- at the current station fitting the six-unit price window.
theorem classify_high_unit {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre earlier:List Layer} {e:Entry} (he:RealEntry T s A pre e)
    (old:List LayerUnit) (cur:LayerUnit) (rest:List LayerUnit) (terminal:Layer)
    (hpre:pre=earlier++layerRows old) (hold:old.length=8)
    (hreal:∀ u∈old,u.real) (hcur:∀ u∈cur::rest,u.real) (hterm:terminal.canStop=0)
    {n:Int} (g:GreedyRun e.state (cur.rows++layerRows rest++[terminal]) n)
    (rowsEq:rows T s A=pre++(cur.rows++layerRows rest++[terminal]))
    (opt:AFGlobal.PhysicalOpt T s A B) (bound:e.cost+n+T.dep s≤B)
    (high:8*(1+(layerWeight old+cur.weight:Int))<AFShort.stock e.state):
    UnitSaturated e.state cur (layerRows rest++[terminal]) n ∨
    UnitShort e.state cur rest terminal n := by
  have hcur0:=hcur cur (by simp)
  obtain ⟨qs,w,hqs,tr,hg,fin⟩:=AFShort.raw_greedy_witness g
  have hmap:qs.map Raw.r=cur.rows++(layerRows rest++[terminal]):=by simpa [List.append_assoc] using hqs
  obtain ⟨qcur,qlater,heq,hqcur,hqlater⟩:=map_raw_split hmap
  rw [heq] at tr hg
  obtain ⟨mid,c,d,ht,hpost,hn⟩:=AFSelection.Actual.raw_split tr
  have hgreedy:=AFShort.greedy_trace_split ht hg
  have releases:∀ q∈qcur,q.p.y=1+q.p.stop:=by
    cases rest with
    | nil=>
      exfalso
      have gg:Run e.state (cur.rows++[terminal]) n:=by simpa [layerRows] using greedy_sound g
      exact high_last_unit_impossible hcur0 hterm gg (layerWeight old+cur.weight) (by omega) high
    | cons u rest=>
      have hu:=hcur u (by simp)
      cases qlater with
      | nil=>simp [layerRows,LayerUnit.rows] at hqlater
      | cons q qtail=>
        have eq:q.r=u.station:=by
          change q.r::qtail.map Raw.r=u.station::(u.corridor++layerRows rest++[terminal]) at hqlater
          exact (List.cons.inj hqlater).1
        have hstation:1≤q.r.canStop:=by rw [eq,hu.1];omega
        have hnon:q.r.terminal=false:=by rw [eq];exact hu.2.1
        cases hpost with
        | @cons _ _ _ _ d' gl tail=>
          have greedyEq:q.x=greedy q.r mid q.p:=hgreedy.2.1
          have step:LegalAF q.r mid q.p (greedy q.r mid q.p):=by rwa [←greedyEq]
          have after:Run (out q.r mid q.p (greedy q.r mid q.p)) (qtail.map Raw.r) d':=by
            rw [←greedyEq];exact AFSelection.Actual.raw_to_run tail fin
          have hr:rows T s A=pre++qcur.map Raw.r++q.r::qtail.map Raw.r:=by
            rw [rowsEq,←hqcur]
            simp only [List.append_assoc]
            rw [←hqlater]
            rfl
          have hb:e.cost+c+(fee q.r q.p (greedy q.r mid q.p):Int)+cut (out q.r mid q.p (greedy q.r mid q.p))+d'+T.dep s≤B:=by
            rw [←greedyEq]
            change n=c+((fee q.r q.p q.x:Int)+cut (out q.r mid q.p q.x)+d') at hn
            omega
          exact all_current_release_actual vs ns va ha he old cur hpre hold hreal hcur0 ht hqcur step after hstation hnon hr opt hb high
  obtain ⟨preSat,endUnit,z,a,b,hsplit,hsatTrace,hsat,hend,hcost,hclass⟩:=split_sat_prefix ht
  rcases hclass with eq|⟨f,tail,eq,bad⟩
  · apply Or.inl
    subst endUnit
    rw [List.append_nil] at hsplit
    cases hend
    refine ⟨rawPairs preSat,mid,a,d,?_,hsat,?_,by omega⟩
    · rw [rawPairs_layers,←hsplit,hqcur]
    · have hpostRun:=AFSelection.Actual.raw_to_run hpost fin
      rwa [hqlater] at hpostRun
  · apply Or.inr
    subst endUnit
    have fullPrefix:qcur++qlater=preSat++f::(tail++qlater):=by rw [hsplit];simp [List.append_assoc]
    have hgreedy':AFShort.allGreedy e.state (preSat++f::tail):=by rw [←hsplit];exact hgreedy.1
    have hG:=AFShort.greedy_trace_split hsatTrace hgreedy'
    have hxf:f.x=greedy f.r z f.p:=hG.2.1
    have hy:f.p.y=1+f.p.stop:=releases f (by rw [hsplit];simp)
    have hcp:∃ rs:List Layer,cur.rows=preSat.map Raw.r++f.r::rs:=by
      rw [←hqcur,hsplit,List.map_append]
      exact ⟨tail.map Raw.r,rfl⟩
    have hrows':rows T s A=pre++(preSat++f::(tail++qlater)).map Raw.r:=by
      rw [←fullPrefix,←heq,hqs,rowsEq]
    cases hend with
    | @cons _ _ _ _ b' gf ht'=> 
      have pfull:=AFShort.rawTrace_append ht' hpost
      have htotal:n=a+(fee f.r f.p f.x:Int)+cut (out f.r z f.p f.x)+(b'+d):=by
        change a+((fee f.r f.p f.x:Int)+cut (out f.r z f.p f.x)+b')=c at hcost
        omega
      have zero:0∈AFShort.debtOutputs z (f::List.take 4 (tail++qlater)):=by
        by_cases hz:(out f.r z f.p f.x).b=0
        · exact List.mem_cons.mpr (.inl hz.symm)
        · have hv:=out_valid gf
          have hpos:0<(out f.r z f.p f.x).b:=by have h0:=hv.2.2;change 0≤(out f.r z f.p f.x).b at h0;omega
          have short:z.a<AFShort.demand f.p:=by
            by_cases h:AFShort.demand f.p≤z.a
            · exact False.elim (bad ⟨hxf,h,hy,hpos⟩)
            · omega
          exact shortage_zero_actual vs ns va ha he old cur hpre hold hreal hcur0 hsatTrace gf pfull fin hcp hrows' opt (by change e.cost+a+(fee f.r f.p f.x:Int)+cut (out f.r z f.p f.x)+(b'+d)+T.dep s≤B;omega) high short
      have hrowsUnit:cur.rows++layerRows rest++[terminal]=(preSat++f::(tail++qlater)).map Raw.r:=by
        rw [←fullPrefix,←heq,hqs]
      obtain ⟨pp,rr,ww,zz,kk,hall,htrace,hzero,hsix,hwindow,hrun,hcost'⟩:=
        high_zero_to_window hsatTrace gf pfull fin zero cur rest terminal hcur hcp hrowsUnit
          (layerWeight old+cur.weight) (by omega) high
      change zz+kk=a+(fee f.r f.p f.x:Int)+cut (out f.r z f.p f.x)+(b'+d) at hcost'
      exact ⟨pp,rr,ww,zz,kk,hall.trans hrowsUnit.symm,htrace,hzero,hsix,hwindow,hrun,by omega⟩

#print axioms classify_high_unit

theorem before_next (leading:List Layer) {us:List LayerUnit} {i:Nat} (hi:i<us.length):
    beforeAt leading us (i+1)=beforeAt leading us i++us[i].rows:=by
  unfold beforeAt
  rw [List.take_succ_eq_append_getElem hi,layerRows_append]
  simp [layerRows,List.append_assoc]

theorem after_next {us:List LayerUnit} {terminal:Layer} {i:Nat} (hi:i<us.length):
    afterAt us terminal i=us[i].rows++afterAt us terminal (i+1):=by
  unfold afterAt
  rw [List.drop_eq_getElem_cons hi]
  change (us[i].rows++layerRows (us.drop (i+1)))++[terminal]=_
  simp [List.append_assoc]

theorem source_cut_classify {T:RootedTree} {s B i:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (leading:List Layer) (us:List LayerUnit) (terminal:Layer)
    (source:rows T s A=leading++layerRows us++[terminal])
    (hr:∀ u∈us,u.real) (ht:terminal.canStop=0) (hi:i<us.length) (h8:8≤i)
    {e:Entry} {n:Int} (he:RealEntry T s A (beforeAt leading us i) e)
    (g:Run e.state (afterAt us terminal i) n)
    (opt:AFGlobal.PhysicalOpt T s A B) (bound:e.cost+n+T.dep s≤B)
    (high:thresholdAt T.vertices.length us i<AFShort.stock e.state):
    UnitSaturated e.state us[i] (afterAt us terminal (i+1)) n ∨
      UnitShort e.state us[i] (us.drop (i+1)) terminal n:=by
  have hv:=AFMainLocal.real_entry_valid he
  obtain ⟨m,hm,greedyRun⟩:=greedy_complete g hv (by simp [Dom])
  have hrows:rows T s A=beforeAt leading us i++afterAt us terminal i:=by rw [cut_partition,source]
  have ho:=real_tail_opt vs ns va ha hrows he g opt bound
  have hcost:n≤m:=ho _ (greedy_sound greedyRun)
  have hmEq:m=n:=by omega
  subst m
  let old:=(us.take i).drop (i-8)
  let earlier:=leading++layerRows ((us.take i).take (i-8))
  let cur:=us[i]
  let rest:=us.drop (i+1)
  have hreal:∀ u∈old,u.real:=fun u hu=>hr u (List.mem_of_mem_take (List.mem_of_mem_drop hu))
  have hcur:∀ u∈cur::rest,u.real:=by
    intro u hu;rcases List.mem_cons.mp hu with eq|hu
    · rw [eq];exact hr cur (List.getElem_mem hi)
    · exact hr u (List.mem_of_mem_drop hu)
  have hpre:beforeAt leading us i=earlier++layerRows old:=by
    unfold beforeAt earlier old
    have h:=layerRows_append ((us.take i).take (i-8)) ((us.take i).drop (i-8))
    rw [List.take_append_drop] at h
    rw [h]
    simp [List.append_assoc]
  obtain ⟨hold,hT⟩:=threshold_window (n:=T.vertices.length) hi h8
  rw [hT] at high
  have hafter:afterAt us terminal i=cur.rows++layerRows rest++[terminal]:=by
    rw [after_next hi];simp [afterAt,cur,rest,List.append_assoc]
  rw [hafter] at greedyRun hrows
  exact classify_high_unit vs ns va ha he old cur rest terminal hpre hold hreal hcur ht greedyRun hrows opt bound high

theorem sat_append {a b c:State} {xs ys:List (Layer×Pick)} {m n:Int}
    (g:AFFixed.SatRun a xs b m) (h:AFFixed.SatRun b ys c n):
    AFFixed.SatRun a (xs++ys) c (m+n):=by
  induction g with
  | nil=>simpa using h
  | cons p g ih=>
    have hh:=AFFixed.SatRun.cons p (ih h)
    simpa [Int.add_assoc] using hh

theorem rows_between {us:List LayerUnit} {i j:Nat} (hi:i≤j) :
    layerRows (us.take j)=layerRows (us.take i)++layerRows ((us.take j).drop i):=by
  have h:=layerRows_append ((us.take j).take i) ((us.take j).drop i)
  rw [List.take_append_drop,List.take_take,Nat.min_eq_left hi] at h
  exact h

theorem append_cur_between {us:List LayerUnit} {i j:Nat} (hi:i≤j) (hj:j<us.length):
    layerRows ((us.take (j+1)).drop i)=layerRows ((us.take j).drop i)++us[j].rows:=by
  rw [List.take_succ_eq_append_getElem hj,List.drop_append_of_le_length (by simp [List.length_take];omega),layerRows_append]
  simp [layerRows]

#print axioms source_cut_classify
#print axioms sat_append
#print axioms rows_between
#print axioms append_cur_between

theorem between_first {us:List LayerUnit} {i j:Nat} (hi:i<j) (hj:j≤us.length):
    layerRows ((us.take j).drop i)=us[i].rows++layerRows ((us.take j).drop (i+1)):=by
  have hh:i<(us.take j).length:=by rw [List.length_take];omega
  rw [List.drop_eq_getElem_cons hh,List.getElem_take]
  rfl

def BlockExit (us:List LayerUnit) (terminal:Layer) (j endIdx:Nat) (w:State) (d:Int):Prop:=
  j=endIdx∨w.b≤32∨∃ hj:j<us.length,UnitShort w us[j] (us.drop (j+1)) terminal d

-- Exact maximal saturated unit prefix, ending only at the real segment
-- boundary, a low debt cut, or a first non-saturated (short) unit.
-- The root proof supplies highAt from the actual non-singleton scale block.
theorem high_block_prefix {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (leading:List Layer) (us:List LayerUnit) (terminal:Layer)
    (source:rows T s A=leading++layerRows us++[terminal])
    (hr:∀ u∈us,u.real) (ht:terminal.canStop=0)
    (opt:AFGlobal.PhysicalOpt T s A B)
    (i k:Nat) (h8:8≤i) (hend:i+k≤us.length)
    (e:Entry) (n:Int) (he:RealEntry T s A (beforeAt leading us i) e)
    (g:Run e.state (afterAt us terminal i) n) (bound:e.cost+n+T.dep s≤B)
    (highAt:∀ j,i≤j→j<i+k→thresholdAt T.vertices.length us j<AFShort.stock e.state):
    ∃ j xs w c d,i≤j∧j≤i+k∧xs.map Prod.fst=layerRows ((us.take j).drop i)∧
      AFFixed.SatRun e.state xs w c∧
      RealEntry T s A (beforeAt leading us j) ⟨w,e.cost+c⟩∧
      Run w (afterAt us terminal j) d∧c+d=n∧BlockExit us terminal j (i+k) w d:=by
  have trivialRows:layerRows ((us.take i).drop i)=[]:=by
    rw [List.drop_of_length_le (by rw [List.length_take];omega)]
    rfl
  induction k generalizing i e n with
  | zero=>
    exact ⟨i,[],e.state,0,n,Nat.le_refl _,by omega,trivialRows.symm,.nil,by simpa using he,g,by omega,.inl (by omega)⟩
  | succ k ih=>
    by_cases low:e.state.b≤32
    · exact ⟨i,[],e.state,0,n,Nat.le_refl _,by omega,trivialRows.symm,.nil,by simpa using he,g,by omega,.inr (.inl low)⟩
    · have hi:i<us.length:=by omega
      have high:=highAt i (by omega) (by omega)
      rcases source_cut_classify vs ns va ha leading us terminal source hr ht hi h8 he g opt bound high with saturated|short
      · obtain ⟨ys,v,a,b,hy,hSat,tail,hcost⟩:=saturated
        have hr':=AFVirtualPhysical.real_entry_append_sat he hSat
        rw [hy,←before_next leading hi] at hr'
        have equal:= (AFFixed.fixed_prefix e.state v ys a hSat).1
        have heStock:AFShort.stock v=AFShort.stock e.state:=equal
        have hbnd:(⟨v,e.cost+a⟩:Entry).cost+b+T.dep s≤B:=by
          change e.cost+a+b+T.dep s≤B
          omega
        have hh:∀ j,i+1≤j→j<i+1+k→thresholdAt T.vertices.length us j<AFShort.stock v:=by
          intro j hj hl
          rw [heStock]
          exact highAt j (by omega) (by omega)
        obtain ⟨j,xs,w,c,d,hj,hj',hm,htrace,hreach,hfinal,hfee,hstop⟩:=
          ih (i+1) (by omega) (by omega) ⟨v,e.cost+a⟩ b hr' tail hbnd hh (by rw [List.drop_of_length_le (by rw [List.length_take];omega)];rfl)
        refine ⟨j,ys++xs,w,a+c,d,by omega,by omega,?_,sat_append hSat htrace,?_,hfinal,by omega,?_⟩
        · rw [List.map_append,hy,hm,between_first (by omega : i<j) (by omega : j≤us.length)]
        · have heq:(⟨w,(⟨v,e.cost+a⟩:Entry).cost+c⟩:Entry)=⟨w,e.cost+(a+c)⟩:=by congr 1;change e.cost+a+c=e.cost+(a+c);omega
          rwa [←heq]
        · rwa [show i+(k+1)=i+1+k by omega]
      · exact ⟨i,[],e.state,0,n,Nat.le_refl _,by omega,trivialRows.symm,.nil,by simpa using he,g,by omega,.inr (.inr ⟨hi,short⟩)⟩

#print axioms between_first
#print axioms high_block_prefix
end AFHighClass
