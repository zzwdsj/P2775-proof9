import AFSegmentRequests
import StationRows
namespace P2775Temporal.AFBridge

def projectAsk (r : Rows.Row) : SegAsk := ⟨r.i,r.u,r.virt⟩
def rowMeta (b : Rows.Block) (i : Nat) : SegRowMeta :=
  ⟨Rows.H b.f i,(Rows.past b.f i).length,(Rows.win b i).length⟩

theorem row_project (b : Rows.Block) (i : Nat) (u : Int) (v : Bool) :
    projectAsk (Rows.row b i u v)=⟨i,u,v⟩ := rfl

theorem terminal_projection (b : Rows.Block) (hi : Int) :
    (Rows.terminal b hi).map projectAsk=terminalReqs b.R hi (b.holes b.R) (rowMeta b) := by
  simp [Rows.terminal,terminalReqs,terminalTop,rowMeta,List.map_map,Function.comp_def,row_project]

theorem low_projection (b : Rows.Block) (lo hi : Int) (u : Nat) :
    (Rows.low b lo hi u).map projectAsk=lowReqs b.R lo hi (rowMeta b) u := by
  have e : Rows.lowTest b lo hi u=fun i=>lowTest lo hi (rowMeta b) i u := by
    funext i
    unfold Rows.lowTest lowTest rowMeta
    dsimp only
    congr 1
  simp [Rows.low,lowReqs,e,List.map_map,Function.comp_def,row_project]

theorem chunk_projection (b : Rows.Block) (lo hi : Int) (i : Nat) :
    (Rows.chunk b lo hi i).map projectAsk=singleVirtualReqs i lo hi (rowMeta b) := by
  have e:Rows.firstV b lo i=firstV i lo (rowMeta b):=rfl
  have f:Rows.lastV b hi i=lastV i hi (rowMeta b):=rfl
  simp [Rows.chunk,singleVirtualReqs,e,f,askCount,List.map_map,Function.comp_def,row_project]
  congr 2
  omega

theorem color_projection (b : Rows.Block) (lo hi : Int) (c : Nat) :
    (Rows.colour b lo hi c).map projectAsk=virtualReqs b.R lo hi (rowMeta b) c := by
  unfold Rows.colour virtualReqs modIndices
  rw [List.map_flatMap]
  apply congrArg (fun f=> (List.range' c ((b.R+5-c)/6) 6).flatMap f)
  funext i
  exact chunk_projection b lo hi i

theorem calls_projection (b : Rows.Block) (base : Bridge.Batch) :
    (Rows.calls b base).map (List.map projectAsk)=
      segmentReqGroups b.R (base.f 0).b (base.f (base.m-1)).b (b.holes b.R) (rowMeta b) := by
  unfold Rows.calls Rows.batches segmentReqGroups
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
  rw [terminal_projection]
  have el: (fun u:Nat=>List.map projectAsk (Rows.low b (base.f 0).b (base.f (base.m-1)).b u)) = lowReqs b.R (base.f 0).b (base.f (base.m-1)).b (rowMeta b) := by
    funext u; exact low_projection b _ _ u
  have ec: (fun c:Nat=>List.map projectAsk (Rows.colour b (base.f 0).b (base.f (base.m-1)).b c)) = virtualReqs b.R (base.f 0).b (base.f (base.m-1)).b (rowMeta b) := by
    funext c; exact color_projection b _ _ c
  rw [el,ec]

def realSelectCharge (b : Bridge.Batch) : SelectCharge :=
  ⟨b.n,b.m,(Bridge.selected b).probes⟩

def realTicketCall (t : Ticket) (b : Rows.Block) (base : Bridge.Batch) : TicketCall :=
  ⟨t,(Rows.calls b base).map fun rs=>realSelectCharge (Rows.assemble base rs)⟩

theorem real_ticket_rows (t : Ticket) (b : Rows.Block) (base : Bridge.Batch) :
    (realTicketCall t b base).rows =
    ((segmentReqGroups b.R (base.f 0).b (base.f (base.m-1)).b (b.holes b.R) (rowMeta b)).map List.length).sum := by
  unfold realTicketCall TicketCall.rows realSelectCharge
  simp only [List.map_map,Function.comp_def,Rows.assemble]
  have e:=congrArg (fun z : List (List SegAsk)=> (z.map List.length).sum) (calls_projection b base)
  simp only [List.map_map,Function.comp_def,List.length_map] at e
  exact e

theorem real_ticket_count (t : Ticket) (b : Rows.Block) (base : Bridge.Batch) :
    (realTicketCall t b base).calls.length=39 := by
  simp [realTicketCall,Rows.calls,Rows.batches]

theorem real_ticket_probes (t : Ticket) (b : Rows.Block) (base : Bridge.Batch)
    (a:Rows.Local b) (c:Rows.Columns base) (q : SelectCharge) (m:q∈(realTicketCall t b base).calls) :
    q.cols=base.m ∧ q.ok := by
  obtain ⟨rs,rm,rfl⟩:=List.mem_map.mp m
  have e:=Rows.segment_batchRows a c rm
  exact ⟨rfl,e.1⟩

theorem real_ticket_writes (b : Rows.Block) (base : Bridge.Batch)
    (a:Rows.Local b) (c:Rows.Columns base) :
    ((Rows.calls b base).map fun rs=>(Bridge.writes (Rows.assemble base rs)).length).sum≤
    16*((Rows.calls b base).map List.length).sum := by
  have e:=map_sum_mono (Rows.calls b base) (fun rs=>(Bridge.writes (Rows.assemble base rs)).length)
    (fun rs=>16*rs.length) (fun rs rm=>by
      exact (Bridge.batchRows_ok (Rows.segment_arrays a c rm).1).2.2.1)
  rw [map_sum_mul] at e
  exact e

theorem actual_segment_ticket_ok (n : Nat) (wins : List Nat) (t : Ticket)
    (b : Rows.Block) (base : Bridge.Batch) (a:Rows.Local b) (c:Rows.Columns base)
    (p:t.2.2.1<t.2.2.2) (R:b.R=t.2.2.2-t.2.2.1)
    (holes:b.holes b.R≤(n:Int)) (cols:base.m≤9*(n+1))
    (wm:((List.range' 1 (b.R-1)).map fun i=>(Rows.win b i).length).sum≤intervalMass wins t.2.2.1 t.2.2.2) :
    (realTicketCall t b base).ok n wins := by
  have q:=segment_req_total n b.R (base.f 0).b (base.f (base.m-1)).b (b.holes b.R) (rowMeta b) holes
  rw [←real_ticket_rows t b base] at q
  have eq:((virtualMeta b.R (base.f 0).b (base.f (base.m-1)).b (rowMeta b)).map VirtualAsk.w).sum=
    ((List.range' 1 (b.R-1)).map fun i=>(Rows.win b i).length).sum := by
    simp [virtualMeta,rowMeta,List.map_map,Function.comp_def]
  rw [eq] at q
  refine ⟨?_,by rw [real_ticket_count]; exact Nat.le_refl 39,?_⟩
  · change (realTicketCall t b base).rows≤n+32*(t.2.2.2-t.2.2.1)+intervalMass wins t.2.2.1 t.2.2.2
    omega
  · intro s m
    have e:=real_ticket_probes t b base a c s m
    exact ⟨by rw [e.1];exact cols,e.2⟩

#print axioms terminal_projection
#print axioms low_projection
#print axioms chunk_projection
#print axioms color_projection
#print axioms calls_projection
#print axioms real_ticket_rows
#print axioms real_ticket_count
#print axioms real_ticket_probes
#print axioms real_ticket_writes
#print axioms actual_segment_ticket_ok

end P2775Temporal.AFBridge