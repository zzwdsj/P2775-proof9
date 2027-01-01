import AFStageNormalizeCover
namespace AFStageSound
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFMainLocal (asEntry)
open AFPrice AFPricePhysical AFPhysicalBatch AFStageTicket AFStageHighCover
open AFZeroSmall (layerRows beforeAt)
abbrev Lab:=P2775Temporal.AFBridge.Label
theorem active_writes_real {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (nmax:T.vertices.length≤1000)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (hi:e.index<L.units.length)
    (valid:∀ v∈e.kept,Valid v.v) (word:∀ v∈e.kept,Bridge.Word v.c)
    (nonneg:∀ v∈e.kept,0≤v.c)
    (real:∀ v∈e.kept,RealEntry T s A (beforeAt L.leading L.units e.index) (asEntry v))
    (w:Bridge.Write) (mem:w∈computedWrites T.vertices.length (layoutSchedule T.vertices.length L) [e]
      (fun t=>geometryFromSlice t (layoutSlice L t))):
    e.index<w.dst∧w.dst≤L.units.length∧
      RealEntry T s A (beforeAt L.leading L.units w.dst) (entry w.state):=by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let geo:=fun t=>geometryFromSlice t (layoutSlice L t)
  obtain ⟨t,tm,wm⟩:=List.mem_flatMap.mp mem
  have tt: t∈allTickets n xs∧t.2.2.1+1<t.2.2.2∧activeTicket n xs [e] t=true:=(actual_propagate_iff n xs _ t).mp tm
  obtain ⟨e',em,ix⟩:=active_has_event n xs [e] t tt.2.2
  simp at em
  subst e'
  have ti:t.2.2.1=e.index:=ix.symm
  let base:=ticketBase (geo t).template (ticketInput n xs [e] t)
  have baseL:base.l=t.2.2.1:=rfl
  have hb:=ticket_first_bound n xs t tt.1
  have endcap:t.2.2.2≤L.units.length:=by simpa [xs,layout_schedule_length] using hb.2
  obtain ⟨qs,qm,zm⟩:=List.mem_flatMap.mp wm
  have ok:Rows.SliceOK (layoutSlice L t):=(layout_slice_geom vs va nmax L eq t tt.1).1
  obtain ⟨col,inp,br⟩:=ticket_base_ready (T:=T) (s:=s) (A:=A) L e t ti valid word nonneg real
  have arr:Bridge.Arrays (Rows.assemble base qs):=(Rows.slice_arrays ok col qm).1
  have lay:Bridge.Layout (Rows.assemble base qs) (site (layerRows (L.units.drop t.2.2.1))):=by
    have hh:=exact_ticket_batch_layout vs va nmax L eq t tt.1 tt.2.1 [e] qs qm []
    simpa using hh
  have sound:=Bridge.write_sound (Bridge.from_arrays arr) zm
  have wh:=source_batch_real arr lay br zm
  have hs:w.src.1<qs.length:=by
    change w.src.1<(Rows.assemble base qs).n
    exact sound.1
  have rowbounds:=row_request_bounds base ok (by change 0<t.2.2.2-t.2.2.1;omega) qs qm w.src.1 hs
  let r:Rows.Row:=qs[w.src.1]
  have reqEq:(Rows.assemble base qs).ask w.src.1=Rows.req r:=Rows.ask_eq base hs
  rw [reqEq] at wh rowbounds
  have rowMatch:=layout_call_row_match vs va nmax L eq t tt.1 tt.2.1 base qs qm r (List.getElem_mem hs)
  have hpos:0<r.i:=rowbounds.1
  have rlimit:r.i≤t.2.2.2-t.2.2.1:=rowbounds.2.1
  have dst:w.dst=base.l+r.i:=by
    have hx:=sound.2.2.1
    -- write destination field is the actual source call's i.
    change w.dst=(Rows.assemble base qs).l+((Rows.assemble base qs).ask w.src.1).i at hx
    rw [reqEq] at hx
    exact hx
  have jEq:t.2.2.1+r.i=w.dst:=by rw [dst,baseL]
  have pr:(Rows.req r).d=(rowPrefix (L.units.drop t.2.2.1) r.i).length:=rowMatch.d
  have pref: (layerRows (L.units.drop t.2.2.1)).take (Rows.req r).d.toNat=rowPrefix (L.units.drop t.2.2.1) r.i:=by
    rw [pr]
    simpa using (AFSourceHigh.prefix_is_take (L.units.drop t.2.2.1) r.i).symm
  have pReal:beforeAt L.leading L.units t.2.2.1++rowPrefix (L.units.drop t.2.2.1) r.i=beforeAt L.leading L.units w.dst:=by
    have h:=before_split L (i:=t.2.2.1) (j:=w.dst) (by omega) (by omega)
    rw [show w.dst-t.2.2.1=r.i by omega] at h
    exact h
  exact ⟨by omega,by omega,by have h:=wh.2;rw [pref,pReal] at h;exact h⟩
#print axioms active_writes_real
end AFStageSound
