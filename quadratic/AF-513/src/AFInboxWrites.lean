import AFTicketGeometry
namespace P2775Temporal.AFBridge

theorem slice_pos_mono {s : Rows.Slice} (h:Rows.SliceOK s) (i j : Nat) (ij:i≤j) (jn:j≤s.N) :
    s.pos i≤s.pos j := by
  induction j with
  | zero=>
    have e:i=0:=by omega
    simp [e]
  | succ j ih=>
    by_cases eq:i=j+1
    · simp [eq]
    · have a:=ih (by omega) (by omega)
      have b:=h.increasing j (by omega)
      omega

theorem req_index_bound (R : Nat) (lo hi h : Int) (meta : Nat→SegRowMeta)
    (rp:0<R) (rs : List SegAsk) (rm:rs∈segmentReqGroups R lo hi h meta) (r : SegAsk) (m:r∈rs) :
    0<r.i ∧ r.i≤R := by
  unfold segmentReqGroups at rm
  rcases List.mem_append.mp rm with ab|vc
  · rcases List.mem_append.mp ab with tc|lc
    · simp at tc
      subst rs
      obtain ⟨u,um,rfl⟩:=List.mem_map.mp m
      exact ⟨rp,Nat.le_refl _⟩
    · obtain ⟨u,um,rfl⟩:=List.mem_map.mp lc
      obtain ⟨i,im,rfl⟩:=List.mem_map.mp m
      obtain ⟨j,jh,eq⟩:=List.mem_range'.mp (List.mem_filter.mp im).1
      simp at eq
      change 0<i ∧ i≤R
      omega
  · obtain ⟨c,cm,rfl⟩:=List.mem_map.mp vc
    obtain ⟨i,im,m⟩:=List.mem_flatMap.mp m
    obtain ⟨j,jh,eq⟩:=List.mem_range'.mp cm
    simp at eq
    have ieq:1≤i ∧ i<R ∧ i%6=c%6 := (mod_index_iff R c i (by omega) (by omega)).mp im
    obtain ⟨v,vm,rfl⟩:=List.mem_map.mp m
    change 0<i ∧ i≤R
    omega

theorem row_request_bounds {s : Rows.Slice} (base : Bridge.Batch) (a:Rows.SliceOK s)
    (rp:0<s.R) (rs : List Rows.Row) (rm:rs∈Rows.calls (Rows.make s) base) (q : Nat) (hq:q<rs.length) :
    let r:=(Rows.assemble base rs).ask q
    0<r.i ∧ r.i≤s.R ∧ 1≤r.d ∧ r.holes=s.holes r.i ∧ r.tasks=s.tasks r.i := by
  rw [Rows.ask_eq base hq]
  have z:rs.map projectAsk∈segmentReqGroups s.R (base.f 0).b (base.f (base.m-1)).b (s.holes s.R) (rowMeta (Rows.make s)) := by
    change rs.map projectAsk∈segmentReqGroups (Rows.make s).R _ _ ((Rows.make s).holes (Rows.make s).R) _
    rw [←calls_projection (Rows.make s) base]
    exact List.mem_map.mpr ⟨rs,rm,rfl⟩
  have m:projectAsk rs[q]∈rs.map projectAsk:=List.mem_map.mpr ⟨rs[q],List.getElem_mem hq,rfl⟩
  have qh:=req_index_bound s.R _ _ _ _ rp _ z _ m
  have geom:∃ i u v,rs[q]=Rows.row (Rows.make s) i u v := by
    unfold Rows.calls Rows.batches at rm
    rcases List.mem_append.mp rm with ab|vc
    · rcases List.mem_append.mp ab with tc|lc
      · simp at tc
        subst rs
        obtain ⟨u,um,eq⟩:=List.mem_map.mp (List.getElem_mem hq)
        exact ⟨s.R,u,false,eq.symm⟩
      · obtain ⟨u,um,rfl⟩:=List.mem_map.mp lc
        obtain ⟨i,im,eq⟩:=List.mem_map.mp (List.getElem_mem hq)
        exact ⟨i,u,false,eq.symm⟩
    · obtain ⟨c,cm,rfl⟩:=List.mem_map.mp vc
      obtain ⟨i,im,eq⟩:=List.mem_flatMap.mp (List.getElem_mem hq)
      obtain ⟨u,um,e⟩:=List.mem_map.mp eq
      exact ⟨i,32+(u:Int),true,e.symm⟩
  obtain ⟨i,u,v,eq⟩:=geom
  rw [eq] at qh ⊢
  change 0<i ∧ i≤s.R at qh
  have a0:s.pos 0<s.pos 1:=a.increasing 0 (by have:=a.finish; omega)
  have a1:=slice_pos_mono a 1 i (by omega) (by have:=a.finish; omega)
  change 0<i ∧ i≤s.R ∧ 1≤(s.pos i:Int)-(s.pos 0:Int) ∧ s.holes i=s.holes i ∧ s.tasks i=s.tasks i
  exact ⟨qh.1,qh.2,by omega,rfl,rfl⟩

def decodeWrite (w : Bridge.Write) : Label :=
  ⟨⟨w.state.a,w.state.l,w.state.b⟩,w.state.c⟩

def ticketWrites (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (geometry : Ticket→TicketGeometry) (t : Ticket) :=
  let g:=geometry t
  let base:=ticketBase g.template (ticketInput n xs es t)
  (Rows.calls (Rows.make g.slice) base).flatMap fun rs=>Bridge.writes (Rows.assemble base rs)

theorem actual_write_cap {b : Bridge.Batch} (a:Bridge.Arrays b) (n : Nat)
    (ic:∀ j<b.m,(b.f j).a≤b.park.k)
    (cap:∀ i<b.n,1≤(b.ask i).d ∧ (b.ask i).holes≤(n:Int) ∧ (b.ask i).tasks≤(n:Int))
    (last:∀ d:Int,0≤d→b.park.last d≤d)
    (w : Bridge.Write) (wm:w∈Bridge.writes b) :
    Valid (decodeWrite w).v ∧ key (decodeWrite w).v≤(n:Int) ∧ (decodeWrite w).v.b≤(n:Int) := by
  have ar:=Bridge.from_arrays a
  have z:=Bridge.write_sound ar wm
  obtain ⟨i,j,m,fit,t,permit,eq⟩:=Bridge.write_iff.mp wm
  have u:=Bridge.callback_filter ar m
  have c:=cap i u.1
  have d:Bridge.avail b.park (b.ask i) (b.f j).a t≤b.park.k := by
    unfold Bridge.avail
    split
    · have e:=ic j u.2.1
      omega
    · have e:=last ((b.ask i).d-1) (by omega)
      have f:=Int.min_le_left (b.park.last ((b.ask i).d-1)) (((b.park.seq (b.f j).a)[t-1]?).getD 0)
      omega
  rw [←eq] at z ⊢
  change (0≤Bridge.avail b.park (b.ask i) (b.f j).a t ∧
      0≤b.park.k-Bridge.avail b.park (b.ask i) (b.f j).a t ∧ 0≤(b.ask i).u-Bridge.back (b.ask i) (b.f j)) ∧
      Bridge.avail b.park (b.ask i) (b.f j).a t+(b.park.k-Bridge.avail b.park (b.ask i) (b.f j).a t)≤(n:Int) ∧
      (b.ask i).u-Bridge.back (b.ask i) (b.f j)≤(n:Int)
  have pp:=permit.2.2.1
  have fc:=fit.2.1
  have fk:=fit.2.2
  have pos:=Bridge.positive (ar.cells i j u.1 u.2.1)
  exact ⟨⟨pp,by omega,by omega⟩,by omega,by omega⟩

#print axioms slice_pos_mono
#print axioms req_index_bound
#print axioms row_request_bounds
#print axioms actual_write_cap

theorem ticket_write_cap_future (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (es : List StageEvent) (geometry : Ticket→TicketGeometry) (t : Ticket)
    (h:(geometry t).good n wins t)
    (p:t.2.2.1<t.2.2.2)
    (inp:∀ v∈ticketInput n xs es t,Valid v.v ∧ key v.v=(t.2.1:Int))
    (word:∀ v∈ticketInput n xs es t,Bridge.Word v.c)
    (capacity:∀ i,1≤i→i≤(geometry t).slice.R→
       (geometry t).slice.holes i≤(n:Int) ∧ (geometry t).slice.tasks i≤(n:Int))
    (last:∀ d:Int,0≤d→(geometry t).template.park.last d≤d)
    (w : Bridge.Write) (wm:w∈ticketWrites n xs es geometry t) :
    (Valid (decodeWrite w).v ∧ key (decodeWrite w).v≤(n:Int) ∧ (decodeWrite w).v.b≤(n:Int)) ∧
      t.2.2.1<w.dst ∧ w.dst≤t.2.2.2 := by
  let g:=geometry t
  let b:=Rows.make g.slice
  let base:=ticketBase g.template (ticketInput n xs es t)
  obtain ⟨rs,rm,m⟩:=List.mem_flatMap.mp wm
  change rs∈Rows.calls b base at rm
  let batch:=Rows.assemble base rs
  change w∈Bridge.writes batch at m
  have c:=base_columns g.template (ticketInput n xs es t) t.2.1 h.2.2.2.1
    (fun v vm=>⟨(inp v vm).2,word v vm⟩)
  have a:Bridge.Arrays batch:=(Rows.slice_arrays h.1 c rm).1
  have rr:g.slice.R=t.2.2.2-t.2.2.1:=h.2.1
  have kp:g.template.park.k=(t.2.1:Int):=h.2.2.2.1
  have lp:g.template.l=t.2.2.1:=h.2.2.2.2.1
  have rp:0<g.slice.R:=by omega
  have cap:∀ i<batch.n,1≤(batch.ask i).d ∧ (batch.ask i).holes≤(n:Int) ∧ (batch.ask i).tasks≤(n:Int) := by
    intro i im
    change i<rs.length at im
    have z:=row_request_bounds base h.1 rp rs rm i im
    have e:=capacity (batch.ask i).i z.1 z.2.1
    exact ⟨z.2.2.1,by rw [z.2.2.2.1];exact e.1,by rw [z.2.2.2.2];exact e.2⟩
  have ic:∀ j<batch.m,(batch.f j).a≤batch.park.k := by
    intro j jm
    change j<(segmentColumns (ticketInput n xs es t)).length at jm
    have q:=inp (segmentColumns (ticketInput n xs es t))[j] ((segment_columns_mem _ _).mp (List.getElem_mem jm))
    have le:((segmentColumns (ticketInput n xs es t))[j]).v.a≤(t.2.1:Int) := by
      have e:=q.1.2.1; unfold key at q; omega
    simpa [batch,Rows.assemble,base,ticketBase,List.getElem?_eq_getElem jm,bridgeOfLabel,kp] using le
  refine ⟨actual_write_cap a n ic cap last w m,?_⟩
  have z:=Bridge.write_sound (Bridge.from_arrays a) m
  have hi:w.src.1<rs.length:=z.1
  have q:=row_request_bounds base h.1 rp rs rm w.src.1 hi
  have dst:w.dst=t.2.2.1+(batch.ask w.src.1).i := by
    have e:=z.2.2.1
    simpa [batch,Rows.assemble,base,ticketBase,lp] using e
  change 0<(batch.ask w.src.1).i ∧ (batch.ask w.src.1).i≤g.slice.R ∧ _ at q
  omega

def computedWrites (n : Nat) (xs : List SchedUnit) (es : List StageEvent) (geometry : Ticket→TicketGeometry) :=
  (actualPropagateTickets n xs (activeTicket n xs es)).flatMap (ticketWrites n xs es geometry)

def readInbox (ws : List Bridge.Write) (i : Nat) :=
  (ws.filter (fun w=>decide (w.dst=i))).map decodeWrite

theorem inbox_members (ws : List Bridge.Write) (i : Nat) (v : Label) :
    v∈readInbox ws i ↔ ∃ w∈ws,w.dst=i ∧ decodeWrite w=v := by
  simp [readInbox,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨w,⟨wm,eq⟩,rfl⟩; exact ⟨w,wm,eq,rfl⟩
  · rintro ⟨w,wm,eq,rfl⟩; exact ⟨w,⟨wm,eq⟩,rfl⟩

theorem computed_inboxes_cap (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (es : List StageEvent) (geometry : Ticket→TicketGeometry)
    (geom:∀ t∈allTickets n xs,(geometry t).good n wins t)
    (fixed:∀ t∈allTickets n xs,∀ v∈ticketInput n xs es t,Valid v.v ∧ key v.v=(t.2.1:Int))
    (words:∀ t∈allTickets n xs,∀ v∈ticketInput n xs es t,Bridge.Word v.c)
    (capacity:∀ t∈allTickets n xs,∀ i,1≤i→i≤(geometry t).slice.R→
       (geometry t).slice.holes i≤(n:Int) ∧ (geometry t).slice.tasks i≤(n:Int))
    (last:∀ t∈allTickets n xs,∀ d:Int,0≤d→(geometry t).template.park.last d≤d) :
    ∀ i,trimCap n (readInbox (computedWrites n xs es geometry) i) := by
  intro i v vm
  obtain ⟨w,m,eq,rfl⟩:=(inbox_members _ _ _).mp vm
  obtain ⟨t,tm,wm⟩:=List.mem_flatMap.mp m
  have h:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp tm
  exact (ticket_write_cap_future n xs wins es geometry t (geom t h.1) (by omega)
    (fixed t h.1) (words t h.1) (capacity t h.1) (last t h.1) w wm).1

#print axioms ticket_write_cap_future
#print axioms inbox_members
#print axioms computed_inboxes_cap

end P2775Temporal.AFBridge