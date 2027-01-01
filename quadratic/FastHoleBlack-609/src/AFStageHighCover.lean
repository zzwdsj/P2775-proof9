import AFStageGeometry
namespace AFStageHighCover
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (LayerUnit layerRows beforeAt afterAt thresholdAt)
open AFPrice AFPricePhysical AFVirtualPhysical AFPhysicalBatch AFHighActual
open AFMainLocal (asEntry)
open AFStageTicket AFStageGeometry
open AFSelection.Actual
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem before_split (L:AFSourceLayout.Layout) {i j:Nat} (le:i≤j) (hj:j≤L.units.length):
    beforeAt L.leading L.units i++rowPrefix (L.units.drop i) (j-i)=beforeAt L.leading L.units j:=by
  unfold beforeAt rowPrefix
  rw [List.take_drop,show i+(j-i)=j by omega]
  rw [List.append_assoc,←layer_rows_append]
  have ht:(L.units.take j).take i=L.units.take i:=by rw [List.take_take,Nat.min_eq_left le]
  rw [←ht,List.take_append_drop]

theorem prefix_segment_eq (us:List LayerUnit) {i j:Nat} (le:i≤j):
    rowPrefix (us.drop i) (j-i)=layerRows ((us.take j).drop i):=by simp [rowPrefix,List.take_drop,show i+(j-i)=j by omega]

theorem remaining_segment_eq (L:AFSourceLayout.Layout) {i j:Nat} (le:i≤j):
    sourceRemaining (L.units.drop i) L.terminal (j-i)=afterAt L.units L.terminal j:=by
  simp [sourceRemaining,afterAt,List.drop_drop,show i+(j-i)=j by omega]

theorem window_segment_eq (L:AFSourceLayout.Layout) {i j endIdx:Nat} (le:i≤j) (hj:j<endIdx) (hb:endIdx≤L.units.length):
    rowWindow (L.units.drop i) (endIdx-i) (j-i)=layerRows ((L.units.drop j).take 6):=by
  unfold rowWindow
  rw [if_neg (by omega : j-i≠endIdx-i),List.drop_drop,show i+(j-i)=j by omega]
  have h:L.units.length-i-(j-i)=L.units.length-j:=by omega
  simp only [List.length_drop,h]
  have length:(L.units.drop j).length=L.units.length-j:=by simp
  rw [←length]
  by_cases h:6≤(L.units.drop j).length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega),List.take_length,List.take_of_length_le (by omega)]

theorem suffix_cons_units (L:AFSourceLayout.Layout) (j:Nat) (hj:j<L.units.length):
    L.units.drop j=L.units[j]::L.units.drop (j+1):=by
  exact List.drop_eq_getElem_cons hj

theorem active_ticket_cover {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (haS:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (hi:e.index<L.units.length)
    (valid:∀ v∈e.kept,Valid v.v)
    (word:∀ v∈e.kept,Bridge.Word v.c)
    (nonneg:∀ v∈e.kept,0≤v.c)
    (real:∀ v∈e.kept,RealEntry T s A (beforeAt L.leading L.units e.index) (asEntry v))
    (v:Lab) (vm:v∈e.kept) (kcap:key v.v≤(T.vertices.length:Int))
    (eligible:segmentEligible T.vertices.length (layoutSchedule T.vertices.length L) e.index v=true)
    {n:Int} (run:Run v.v (afterAt L.units L.terminal e.index) n)
    (opt:AFGlobal.PhysicalOpt T s A B) (bound:v.c+n+T.dep s≤B):
    (AFHighClass.UnitShort v.v L.units[e.index] (L.units.drop (e.index+1)) L.terminal n)∨
    ∃ z∈computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
      (fun t=>geometryFromSlice t (layoutSlice L t)),
      e.index<z.dst∧z.dst≤L.units.length∧
      RealEntry T s A (beforeAt L.leading L.units z.dst) (entry z.state)∧
      ((z.dst=stageEnd T.vertices.length (layoutSchedule T.vertices.length L) e.index v∨(entry z.state).state.b≤32)∧
        AFPrice.stock (entry z.state).state=AFPrice.stock v.v∧
        (∃ m,Run (entry z.state).state (afterAt L.units L.terminal z.dst) m∧(entry z.state).cost+m+T.dep s≤B)
       ∨ (∃ hj:z.dst<L.units.length,∃ m,AFHighClass.UnitShort (entry z.state).state L.units[z.dst] (L.units.drop (z.dst+1)) L.terminal m∧(entry z.state).cost+m+T.dep s≤B)):=by
  let N:=T.vertices.length
  let sched:=layoutSchedule N L
  have hidx:e.index<sched.length:=by simpa [sched,layout_schedule_length] using hi
  obtain ⟨ticket,tm,tk,ti,te,vm'⟩:=stage_ticket_active N sched e v hidx vm (valid v vm) kcap eligible
  have tt:ticket∈allTickets N sched∧ticket.2.2.1+1<ticket.2.2.2∧activeTicket N sched [e] ticket=true:=
    (actual_propagate_iff N sched _ ticket).mp tm
  have hb:=ticket_first_bound N sched ticket tt.1
  have endcap:ticket.2.2.2≤L.units.length:=by simpa [sched,layout_schedule_length] using hb.2
  let k:=ticket.2.2.2-ticket.2.2.1
  have ek:e.index+k=ticket.2.2.2:=by dsimp [k];omega
  have high:=ticket_high_range N L ticket tt.1 tt.2.1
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
    let geo:=fun t=>geometryFromSlice t (layoutSlice L t)
    let base:=ticketBase (geo ticket).template (ticketInput N sched [e] ticket)
    have baseL:base.l=ticket.2.2.1:=rfl
    obtain ⟨col,inp,br⟩:=ticket_base_ready (T:=T) (s:=s) (A:=A) L e ticket ti valid word nonneg real
    obtain ⟨p,pc,pe⟩:=ticketColumn_exists (template:=(geo ticket).template) vm'
    change entry (base.f p)=asEntry v at pe
    have pcap:p<base.m:=pc
    have tr':AFFixed.SatRun (entry (base.f p)).state ps w c:=by rw [pe];exact htr
    have hcost':(base.f p).c+c+d+T.dep s≤B:=by
      have fee:=congrArg AFPrice.Entry.cost pe
      change (base.f p).c=v.c at fee
      rw [fee]
      omega
    have hstock:= (AFFixed.fixed_prefix _ _ _ _ htr).1
    have parkEq:base.park=(geometryFromSlice ticket (layoutSlice L ticket)).template.park:=rfl
    have ok:Rows.SliceOK (layoutSlice L ticket):=(layout_slice_geom vs va nmax L eq ticket tt.1).1
    have kind:=AFHighDispatch.block_exit_kind htr hne exit
    rcases kind.2 with endEq|low|⟨jcap,hw,short⟩
    · have boundary:i=k∨w.b≤32:=.inl (by omega)
      have post':Run w (sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i) d:=by rwa [tailEq]
      obtain ⟨qs,qm,z,zm,dest,zreal,zb,zk,m,zrun,zfee⟩:=
        AFSourceDispatch.actual_exact_segment vs va nmax L eq ticket tt.1 tt.2.1 ok base col parkEq br inp
          p i pcap ip iCap tr' psRows post' boundary hne
      have dz:z.dst=j:=by rw [dest,baseL];omega
      refine ⟨z,active_write_mem N sched e geo ticket tm qm zm,by omega,by omega,?_,.inl ⟨?_,?_,m,?_,by omega⟩⟩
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
        AFSourceDispatch.actual_exact_segment vs va nmax L eq ticket tt.1 tt.2.1 ok base col parkEq br inp p i pcap ip iCap tr' psRows post' boundary hne
      have dz:z.dst=j:=by rw [dest,baseL];omega
      refine ⟨z,active_write_mem N sched e geo ticket tm qm zm,by omega,by omega,?_,.inl ⟨.inr (by omega),?_,m,?_,by omega⟩⟩
      · rw [dz]
        rwa [pReal] at zreal
      · rw [zk];exact hstock
      · rw [dz]
        rwa [tailEq] at zrun
    · by_cases endEq:j=e.index+k
      · have boundary:i=k∨w.b≤32:=.inl (by omega)
        have post':Run w (sourceRemaining (L.units.drop ticket.2.2.1) L.terminal i) d:=by rwa [tailEq]
        obtain ⟨qs,qm,z,zm,dest,zreal,zb,zk,m,zrun,zfee⟩:=
          AFSourceDispatch.actual_exact_segment vs va nmax L eq ticket tt.1 tt.2.1 ok base col parkEq br inp
            p i pcap ip iCap tr' psRows post' boundary hne
        have dz:z.dst=j:=by rw [dest,baseL];omega
        refine ⟨z,active_write_mem N sched e geo ticket tm qm zm,by omega,by omega,?_,.inl ⟨.inl (by change z.dst=stageEnd N sched e.index v;omega),?_,m,?_,by omega⟩⟩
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
          AFSourceVirtualDispatch.actual_virtual_segment vs ns va haS nmax L eq ticket tt.1 tt.2.1 ok base col parkEq br inp
            p i pcap ip (by omega) tr' psRows raw zero cnt hws hwin sh post hw hne totalRows opt hB
        have dz:z.dst=j:=by rw [dest,baseL];omega
        refine ⟨z,active_write_mem N sched e geo ticket tm qm zm,by omega,by omega,?_,.inr ?_⟩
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
#print axioms before_split
#print axioms prefix_segment_eq
#print axioms remaining_segment_eq
#print axioms window_segment_eq
#print axioms suffix_cons_units
#print axioms active_ticket_cover
end AFStageHighCover
