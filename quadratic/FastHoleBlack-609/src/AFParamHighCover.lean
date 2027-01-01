import AFParamHighSource
namespace AFParamHighCover
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFMainLocal (asEntry)
open AFPrice AFPricePhysical AFPhysicalBatch AFStageTicket AFStageHighCover
open AFZeroSmall (LayerUnit layerRows beforeAt afterAt thresholdAt)
open AFSelection.Actual
abbrev Lab:=P2775Temporal.AFBridge.Label
theorem active_ticket_cover {T:RootedTree} {s B:Nat} {A:Holes}
    (G:Scan.Adj T) (C:Nat) (hc:C≤T.vertices.length) (cc:OptimalCappedBudget.cap G ⟨s,A⟩≤C)
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (haS:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (hi:e.index<L.units.length)
    (valid:∀ v∈e.kept,Valid v.v)
    (word:∀ v∈e.kept,Bridge.Word v.c)
    (nonneg:∀ v∈e.kept,0≤v.c)
    (real:∀ v∈e.kept,RealEntry T s A (beforeAt L.leading L.units e.index) (asEntry v))
    (v:Lab) (vm:v∈e.kept) (kcap:key v.v≤(C:Int))
    (eligible:segmentEligible C (layoutSchedule T.vertices.length L) e.index v=true)
    {n:Int} (run:Run v.v (afterAt L.units L.terminal e.index) n)
    (opt:AFGlobal.PhysicalOpt T s A B) (bound:v.c+n+T.dep s≤B):
    (AFHighClass.UnitShort v.v L.units[e.index] (L.units.drop (e.index+1)) L.terminal n)∨
    ∃ z∈computedWrites C (layoutSchedule T.vertices.length L) [e]
      (fun t=>AFParameterGeometry.geometry C L t),
      e.index<z.dst∧z.dst≤L.units.length∧
      RealEntry T s A (beforeAt L.leading L.units z.dst) (entry z.state)∧
      ((z.dst=stageEnd C (layoutSchedule T.vertices.length L) e.index v∨(entry z.state).state.b≤32)∧
        AFPrice.stock (entry z.state).state=AFPrice.stock v.v∧
        (∃ m,Run (entry z.state).state (afterAt L.units L.terminal z.dst) m∧(entry z.state).cost+m+T.dep s≤B)
       ∨ (∃ hj:z.dst<L.units.length,∃ m,AFHighClass.UnitShort (entry z.state).state L.units[z.dst] (L.units.drop (z.dst+1)) L.terminal m∧(entry z.state).cost+m+T.dep s≤B)):=by
  let N:=T.vertices.length
  let sched:=layoutSchedule N L
  have hidx:e.index<sched.length:=by simpa [sched,layout_schedule_length] using hi
  obtain ⟨ticket,tm,tk,ti,te,vm'⟩:=stage_ticket_active C sched e v hidx vm (valid v vm) kcap eligible
  have tt:ticket∈allTickets C sched∧ticket.2.2.1+1<ticket.2.2.2∧activeTicket C sched [e] ticket=true:=
    (actual_propagate_iff C sched _ ticket).mp tm
  have hb:=ticket_first_bound C sched ticket tt.1
  have endcap:ticket.2.2.2≤L.units.length:=by simpa [sched,layout_schedule_length] using hb.2
  let k:=ticket.2.2.2-ticket.2.2.1
  have ek:e.index+k=ticket.2.2.2:=by dsimp [k];omega
  have high:=AFParamTicket.ticket_high_range N C hc L ticket tt.1 tt.2.1
  have stockEq:(ticket.2.1:Int)=AFPrice.stock v.v:=by
    have h:0≤key v.v:=by
      unfold key
      have h:=valid v vm
      have h1:=h.1
      have h2:=h.2.1
      omega
    rw [tk,Int.toNat_of_nonneg h]
    rfl
  have realHigh:∀ j,e.index≤j→j<e.index+k→thresholdAt N L.units j<AFShort.stock (asEntry v).state:=by
    intro j lo hj
    have h:=high.2 j (by omega) (by omega)
    rw [stockEq] at h
    exact h
  have source:=AFSourceLayout.rows_eq L
  rw [eq] at source
  obtain ⟨j,ps,w,c,d,lo,hj,pr,htr,hr,hpost,hcost,exit⟩:=
    AFHighClass.high_block_prefix vs ns va haS L.leading L.units L.terminal source L.unitsReal L.terminalStop opt
      e.index k (by omega) (by omega) (asEntry v) n (real v vm) run bound realHigh
  by_cases j0:j=e.index
  · subst j
    have hp:ps=[]:=by
      have h:((L.units.take e.index).drop e.index)=[]:=by apply List.drop_of_length_le;simp;omega
      rw [h] at pr
      simpa [layerRows] using pr
    subst ps
    cases htr
    rcases exit with endEq|low|⟨hj,sh⟩
    · omega
    · unfold segmentEligible at eligible
      simp only [decide_eq_true_eq] at eligible
      change v.v.b≤32 at low
      omega
    · left
      have h0:d=n:=by omega
      rwa [h0] at sh
  · right
    let i:=j-ticket.2.2.1
    have ip:0<i:=by dsimp [i];omega
    have iCap:i≤k:=by dsimp [i,k];omega
    have ji:ticket.2.2.1+i=j:=by dsimp [i];omega
    have psRows:ps.map Prod.fst=rowPrefix (L.units.drop ticket.2.2.1) i:=by
      rw [pr,show i=j-e.index by dsimp [i];omega,ti,prefix_segment_eq L.units lo]
    have pReal:beforeAt L.leading L.units ticket.2.2.1++ps.map Prod.fst=beforeAt L.leading L.units j:=by
      rw [psRows]
      exact before_split L (by omega) (by omega)
    have tailEq:sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i=afterAt L.units L.terminal j:=
      remaining_segment_eq L (by omega)
    have hne:ps≠[]:=by
      intro h
      rw [h] at psRows
      have ii:i≤(L.units.drop ticket.2.2.1).length:=by
        rw [List.length_drop]
        dsimp [i]
        omega
      have hp:0<(rowPrefix (L.units.drop ticket.2.2.1) i).length:=by
        have len:0<((L.units.drop ticket.2.2.1).take i).length:=by rw [List.length_take,Nat.min_eq_left ii];exact ip
        unfold rowPrefix
        cases es:(L.units.drop ticket.2.2.1).take i with
        | nil=>simp [es] at len
        | cons u us=>simp [layerRows,LayerUnit.rows]
      simp at psRows
      rw [psRows] at hp
      simp at hp
    let geo:=fun t=>AFParameterGeometry.geometry C L t
    let base:=ticketBase (geo ticket).template (ticketInput C sched [e] ticket)
    have baseL:base.l=ticket.2.2.1:=rfl
    obtain ⟨col,inp,br⟩:=AFParamTicket.ticket_base_ready (T:=T) (s:=s) (A:=A) C L e ticket ti valid word nonneg real
    obtain ⟨p,pc,pe⟩:=ticketColumn_exists (template:=(geo ticket).template) vm'
    change entry (base.f p)=asEntry v at pe
    have pcap:p<base.m:=pc
    have tr':AFFixed.SatRun (entry (base.f p)).state ps w c:=by rw [pe];exact htr
    have hcost':(base.f p).c+c+d+T.dep s≤B:=by
      have fee:=congrArg AFPrice.Entry.cost pe
      change (base.f p).c=v.c at fee
      rw [fee]
      omega
    have shape:(beforeAt L.leading L.units ticket.2.2.1++ps.map Prod.fst)++sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i=Scan.rows T s A:=by
      rw [pReal,tailEq,AFZeroSmall.cut_partition]
      exact source.symm
    have hstock:= (AFFixed.fixed_prefix _ _ _ _ htr).1
    have parkEq:base.park=(AFParameterGeometry.geometry C L ticket).template.park:=rfl
    have ok:Rows.SliceOK (AFParamHighRows.sl C L ticket):=AFParamHighRows.ok vs va nmax L eq C ticket tt.1
    have kind:=AFHighDispatch.block_exit_kind htr hne exit
    rcases kind.2 with endEq|low|⟨jcap,hw,short⟩
    · have boundary:i=k∨w.b≤32:=.inl (by omega)
      have post':Run w (sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i) d:=by rwa [tailEq]
      obtain ⟨qs,qm,z,zm,dest,zreal,zb,zk,m,zrun,zfee⟩:=
        AFParamHighSource.actual_exact_segment G C hc cc vs ns va haS nmax L eq ticket tt.1 tt.2.1 ok base col parkEq br inp
          p i pcap ip iCap tr' psRows post' boundary hne shape opt (by omega)
      have dz:z.dst=j:=by rw [dest,baseL];omega
      refine ⟨z,active_write_mem C sched e geo ticket tm qm zm,by omega,by omega,?_,.inl ⟨?_,?_,m,?_,by omega⟩⟩
      · rw [dz]
        rwa [pReal] at zreal
      · left
        rw [dz,←te]
        exact endEq.trans ek
      · rw [zk];exact hstock
      · rw [dz]
        rwa [tailEq] at zrun
    · have boundary:i=k∨w.b≤32:=.inr low.2
      have post':Run w (sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i) d:=by rwa [tailEq]
      obtain ⟨qs,qm,z,zm,dest,zreal,zb,zk,m,zrun,zfee⟩:=
        AFParamHighSource.actual_exact_segment G C hc cc vs ns va haS nmax L eq ticket tt.1 tt.2.1 ok base col parkEq br inp p i pcap ip iCap tr' psRows post' boundary hne shape opt (by omega)
      have dz:z.dst=j:=by rw [dest,baseL];omega
      refine ⟨z,active_write_mem C sched e geo ticket tm qm zm,by omega,by omega,?_,.inl ⟨.inr (by omega),?_,m,?_,by omega⟩⟩
      · rw [dz]
        rwa [pReal] at zreal
      · rw [zk];exact hstock
      · rw [dz]
        rwa [tailEq] at zrun
    · by_cases endEq:j=e.index+k
      · have boundary:i=k∨w.b≤32:=.inl (by omega)
        have post':Run w (sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i) d:=by rwa [tailEq]
        obtain ⟨qs,qm,z,zm,dest,zreal,zb,zk,m,zrun,zfee⟩:=
          AFParamHighSource.actual_exact_segment G C hc cc vs ns va haS nmax L eq ticket tt.1 tt.2.1 ok base col parkEq br inp
            p i pcap ip iCap tr' psRows post' boundary hne shape opt (by omega)
        have dz:z.dst=j:=by rw [dest,baseL];omega
        refine ⟨z,active_write_mem C sched e geo ticket tm qm zm,by omega,by omega,?_,.inl ⟨.inl (by change z.dst=stageEnd C sched e.index v;omega),?_,m,?_,by omega⟩⟩
        · rw [dz]
          rwa [pReal] at zreal
        · rw [zk];exact hstock
        · rw [dz]
          rwa [tailEq] at zrun
      · obtain ⟨front,tail,mid,tailCost,a,srows,raw,zero,cnt,win,post,cost⟩:=short
        have sh:sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i=front.map Raw.r++tail:=by
          rw [tailEq,afterAt,suffix_cons_units L j jcap]
          exact srows.symm
        have wEq:=window_segment_eq L (i:=ticket.2.2.1) (j:=j) (endIdx:=ticket.2.2.2) (by omega) (by omega) endcap
        have hwin:∃ rest,rowWindow (L.units.drop ticket.2.2.1) k i=front.map Raw.r++rest:=by
          rw [wEq,suffix_cons_units L j jcap]
          exact win
        have totalRows:rows T s A=(beforeAt L.leading L.units ticket.2.2.1++ps.map Prod.fst)++front.map Raw.r++tail:=by
          rw [pReal,List.append_assoc,←sh,tailEq,AFZeroSmall.cut_partition]
          exact source
        have hws:∀ q∈front,q.r.side.Pairwise (·≤·):=by
          intro q hq
          apply AFHighDispatch.source_sorted_rows vs va (xs:=front.map Raw.r)
          · intro x hx
            rw [totalRows]
            exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hx)))
          · exact List.mem_map.mpr ⟨q,hq,rfl⟩
        have total:rows T s A=beforeAt L.leading L.units e.index++afterAt L.units L.terminal e.index:=by
          rw [AFZeroSmall.cut_partition];exact source
        obtain ⟨actual,budget,upper⟩:=physical_from_real_entry vs ns va haS total (real v vm) run
        have optLower:=opt actual budget
        change (actual:Int)≤v.c+n+T.dep s at upper
        have feq:=congrArg AFPrice.Entry.cost pe
        change (base.f p).c=v.c at feq
        have hB:(B:Int)=(base.f p).c+c+tailCost+a+T.dep s:=by rw [feq];omega
        obtain ⟨qs,qm,z,zm,dest,zreal,rs,w',c',n',rrows,rtrace,rzero,rtail,rfee⟩:=
          AFParamHighSource.actual_virtual_segment G C hc cc vs ns va haS nmax L eq ticket tt.1 tt.2.1 ok base col parkEq br inp
            p i pcap ip (by omega) tr' psRows raw zero cnt hws hwin sh post hw hne totalRows opt hB
        have dz:z.dst=j:=by rw [dest,baseL];omega
        refine ⟨z,active_write_mem C sched e geo ticket tm qm zm,by omega,by omega,?_,.inr ?_⟩
        · rw [dz]
          rwa [pReal] at zreal
        · rw [dz]
          refine ⟨jcap,c'+n',?_,by omega⟩
          refine ⟨rs,tail,w',c',n',?_,rtrace,rzero,?_,?_,rtail,rfl⟩
          · rwa [rrows]
          · rw [AFProgressNormalize.stationTotal_congr rrows]
            exact cnt
          · rw [rrows]
            exact win

#print axioms active_ticket_cover
end AFParamHighCover

