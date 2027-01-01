import AFSourceFinish
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Tree P2775Concrete P2775Staged Scan
open AFZeroSmall (layerRows)
open AFPricePhysical AFMain AFMainLocal

theorem global_write_singleton (n : Nat) (xs:List SchedUnit) (es:List StageEvent)
    (nd:(es.map StageEvent.index).Nodup) (geom:Ticket→TicketGeometry) (w:Bridge.Write) :
    w∈computedWrites n xs es geom ↔ ∃ e∈es,w∈computedWrites n xs [e] geom := by
  constructor
  · intro wm
    obtain ⟨t,tm,ww⟩:=List.mem_flatMap.mp wm
    have ext:=(actual_propagate_iff n xs (activeTicket n xs es) t).mp tm
    obtain ⟨e,em,eq⟩:=active_has_event n xs es t ext.2.2
    have glob:=ticket_input_single n xs es t nd e em eq
    have loc:=ticket_input_single n xs [e] t (by simp) e (by simp) eq
    have inp:ticketInput n xs es t=ticketInput n xs [e] t:=glob.trans loc.symm
    have act:activeTicket n xs [e] t=true:=by
      unfold activeTicket
      rw [←inp]
      exact ext.2.2
    refine ⟨e,em,List.mem_flatMap.mpr ⟨t,(actual_propagate_iff n xs (activeTicket n xs [e]) t).mpr ⟨ext.1,ext.2.1,act⟩,?_⟩⟩
    unfold ticketWrites at ww ⊢
    rwa [←inp]
  · rintro ⟨e,em,wm⟩
    exact singleton_writes_global_subset n xs es e em nd geom w wm

-- This returns the ordinary table and all writes at the end of exactly the
-- same recursive calls as runCausalExact. The C++ consumes only the final bin.
def causalFinalPair (n:Nat) (xs:List SchedUnit) (wins:List Nat) (geom:Ticket→TicketGeometry) :
    Nat→List SiteArgs→List Label→List Bridge.Write→List Label×List Bridge.Write
  | _,[],f,ws=>(f,ws)
  | i,a::as,f,ws=>
    let q:=readInbox ws i
    let e:=exactStageRecord n xs wins i a f q
    causalFinalPair n xs wins geom (i+1) as e.out (ws++computedWrites n xs [e] geom)

theorem causal_final_ordinary (n:Nat) (xs:List SchedUnit) (wins:List Nat) (geom:Ticket→TicketGeometry)
    (i:Nat) (as:List SiteArgs) (f:List Label) (ws:List Bridge.Write) :
    (causalFinalPair n xs wins geom i as f ws).1=
      (((causalEvents n xs wins geom i as f ws).getLast?).map StageEvent.out).getD f := by
  induction as generalizing i f ws with
  | nil=>rfl
  | cons a as ih=>
    let e:=exactStageRecord n xs wins i a f (readInbox ws i)
    let back:=causalEvents n xs wins geom (i+1) as e.out (ws++computedWrites n xs [e] geom)
    have q:=ih (i+1) e.out (ws++computedWrites n xs [e] geom)
    change (causalFinalPair n xs wins geom (i+1) as e.out (ws++computedWrites n xs [e] geom)).1=
      ((e::back).getLast?.map StageEvent.out).getD f
    rw [q]
    change (back.getLast?.map StageEvent.out).getD e.out=((e::back).getLast?.map StageEvent.out).getD f
    cases back with
    | nil=>simp
    | cons b bs=>
      cases h:(b::bs).getLast? with
      | none=>simp at h
      | some z=>simp [List.getLast?_cons,h]

theorem causal_final_writes (n:Nat) (xs:List SchedUnit) (wins:List Nat) (geom:Ticket→TicketGeometry)
    (i:Nat) (as:List SiteArgs) (f:List Label) (ws:List Bridge.Write) :
    (causalFinalPair n xs wins geom i as f ws).2=
      ws++(causalEvents n xs wins geom i as f ws).flatMap (fun e=>computedWrites n xs [e] geom) := by
  induction as generalizing i f ws with
  | nil=>simp [causalFinalPair,causalEvents,runCausalExact]
  | cons a as ih=>
    let e:=exactStageRecord n xs wins i a f (readInbox ws i)
    let back:=causalEvents n xs wins geom (i+1) as e.out (ws++computedWrites n xs [e] geom)
    change (causalFinalPair n xs wins geom (i+1) as e.out (ws++computedWrites n xs [e] geom)).2=
      ws++(e::back).flatMap (fun e=>computedWrites n xs [e] geom)
    rw [ih]
    change (ws++computedWrites n xs [e] geom)++back.flatMap _=ws++(e::back).flatMap _
    simp [List.append_assoc]

def exactSourceFinalPair (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) :=
  causalFinalPair T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
    (fun t=>geometryFromSlice t (layoutSlice L t)) 0 (trueSourceSites T.vertices.length L)
    (exactSourceInit G s A L) []

def exactSourceFinal (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) : List Label :=
  let z:=exactSourceFinalPair G s A L
  z.1++readInbox z.2 L.units.length

theorem source_final_pair_fields (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let geom:=fun t=>geometryFromSlice t (layoutSlice L t)
    let es:=exactSourceEvents G s A L
    let z:=exactSourceFinalPair G s A L
    z.1=(es.getLast?.map StageEvent.out).getD (exactSourceInit G s A L) ∧
    ∀ w,w∈z.2 ↔ w∈computedWrites n xs es geom := by
  dsimp only
  refine ⟨causal_final_ordinary _ _ _ _ _ _ _ _,?_⟩
  intro w
  unfold exactSourceFinalPair
  rw [causal_final_writes]
  simp only [List.nil_append,List.mem_flatMap]
  exact (global_write_singleton _ _ _ (exact_source_events_nodup G s A L) _ w).symm

theorem source_final_members (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout) (v:Label) :
    v∈exactSourceFinal G s A L ↔
      v∈((exactSourceEvents G s A L).getLast?.map StageEvent.out).getD (exactSourceInit G s A L) ∨
      v∈readInbox (computedWrites T.vertices.length (layoutSchedule T.vertices.length L)
        (exactSourceEvents G s A L) (fun t=>geometryFromSlice t (layoutSlice L t))) L.units.length := by
  have h:=source_final_pair_fields G s A L
  unfold exactSourceFinal
  dsimp only
  rw [List.mem_append,h.1,inbox_members,inbox_members]
  simp [h.2]

theorem first_inbox_empty (G:Scan.Adj T) (s:Nat) (A:Holes) (L:AFSourceLayout.Layout)
    (a:SiteArgs) (as:List SiteArgs) (h:trueSourceSites T.vertices.length L=a::as) :
    (runCausalExact T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
      (fun t=>geometryFromSlice t (layoutSlice L t)) 0 (trueSourceSites T.vertices.length L)
      (exactSourceInit G s A L) []).head? =
      some (exactStageRecord T.vertices.length (layoutSchedule T.vertices.length L) (layoutWins L)
        0 a (exactSourceInit G s A L) [],[]) := by
  rw [h]
  rfl

#print axioms global_write_singleton
#print axioms causal_final_ordinary
#print axioms causal_final_writes
#print axioms source_final_pair_fields
#print axioms source_final_members
#print axioms first_inbox_empty
end P2775Temporal.AFBridge