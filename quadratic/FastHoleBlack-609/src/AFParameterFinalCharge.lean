import AFParameterExecution
import AFPreRunCharge
namespace AFParameterFinalCharge
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open AFParamEntry AFParamCharge AFParamSchedule AFParamRows AFParameterTotal AFParameterArms AFParameterExecution
variable {T:RootedTree}

def walls (A:Holes) : Seed→Nat
  | .child _ | .probe _=>0
  | .deep l u _=>(afChain A (l++[u])).blocked
def seedH (G:Scan.Adj T) (A:Holes) (s:Nat) (z:Seed) : Int :=
  let v:=G.vectors A (site s z).1 (site s z).2
  (v.y0:Int)+v.gf.length-walls A z
def seedFixed (T:RootedTree) (s:Nat) : Seed→Bool
  | .child _ | .probe _=>decide (T.par s=T.root)
  | .deep _ _ _=>false

def rootWindows (G:Scan.Adj T) (A:Holes) (s C:Nat) :=
  let white:=column G A s
  let black:=column G (fun x=>!A x) s
  let p:StaticPoolBounds.Pool:=⟨white.length,black.length,white.length,white.length,C+2⟩
  StaticPoolBounds.buildWork (fun _=>true) white (StaticPoolBounds.Hlo p) (StaticPoolBounds.Hhi p)+
    StaticPoolBounds.buildWork (fun _=>true) black (StaticPoolBounds.Wlo p) (StaticPoolBounds.Whi p)+
    StaticPoolBounds.buildWork (fun _=>true) black 0 (StaticPoolBounds.Tophi p)

-- Separate root fixed windows are needed even when afSeeds omits shallow
-- child on a unary start arm. No extra arm premise.
def entryParameter (G:Scan.Adj T) (A:Holes) (s C:Nat) :=
  staticEntryProxy G s A C []+
  ((seedWindows G A s C (seedH G A s) (seedFixed T s)).map ArmWindow.charge).sum+
  ((G.kids s).map fun y=>(fixedWindow G A s C y).charge).sum+
  rootWindows G A s C

theorem entry_parameter_bound (G:Scan.Adj T) (A:Holes) {s:Nat}
    (vs:T.valid s) (ns:s≠T.root) (C:Nat) (hc:C≤T.vertices.length) :
    entryParameter G A s C≤4700*((T.vertices.length+1)*(C+1)) := by
  let N:=T.vertices.length
  let U:=(N+1)*(C+1)
  have base:=static_entry_parameter (A:=A) G vs ns C hc [] (by simp) (by simp) (by simp)
  have seeds:=seed_windows_bound G A vs ns C (seedH G A s) (seedFixed T s)
  have fix:=fixed_windows_bound G A vs ns C
  have root:=root_all_work (column G A s) (column G (fun x=>!A x) s) C
  change rootWindows G A s C≤4*C+14 at root
  have nle:N≤U:=by
    have a:=Nat.mul_le_mul (show N≤N+1 by omega) (show 1≤C+1 by omega)
    simpa using a
  have nc:N*C≤U:=Nat.mul_le_mul (by omega) (by omega)
  have c1:C+1≤U:=by
    have q:=Nat.mul_le_mul (show 1≤N+1 by omega) (Nat.le_refl (C+1))
    simpa using q
  -- Combine the N and NC terms jointly, avoiding a spurious constant loss.
  have sum:N+N*C≤U:=by
    have e:=Nat.mul_le_mul (show N≤N+1 by omega) (Nat.le_refl (C+1))
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
  have total:88*N+16*N*C+4*C+14≤110*U:=by
    rw [Nat.mul_assoc 16]
    omega
  unfold entryParameter
  change staticEntryProxy G s A C []≤4500*U at base
  change ((seedWindows G A s C (seedH G A s) (seedFixed T s)).map ArmWindow.charge).sum≤66*N+12*N*C at seeds
  change ((G.kids s).map fun y=>(fixedWindow G A s C y).charge).sum≤22*N+4*N*C at fix
  simp only [Nat.mul_assoc] at seeds fix
  simp only [Nat.mul_assoc] at total
  change _≤4700*U
  omega

-- The original per-stage recursion instantiated with the production cap
-- C, clipped tasks/holes, physical threshold N, real source depth arrays,
-- and exact one/four dispatch; no arbitrary ledger/call/arm assumptions.
def parameterCharge (G:Scan.Adj T) (s:Nat) (A:Holes) (C:Nat) (L:AFSourceLayout.Layout) :=
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let events:=parameterEvents G s A C L
  let cs:=geometryCalls C xs events (AFParameterGeometry.geometry C L)
  let input:=(events.map fun e=>e.kept.length).sum
  let rowBill:=(events.map fun e=>e.groups.rowBill).sum+
    AFParameterStart.leadingRows G s A C L
  let ini:=(AFParameterStart.entries G s A C).length
  entryParameter G A s C+mainParameter N C xs wins (makeLedger N C input rowBill ini) (cs.flatMap TicketCall.calls)

set_option maxHeartbeats 2200000 in
theorem parameter_charge_exact (G:Scan.Adj T) {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (C:Nat) (hc:C≤T.vertices.length)
    (L:AFSourceLayout.Layout) (shape:L.rows=rows T s A) :
    parameterCharge G s A C L≤50000000*((T.vertices.length+1)*(C+1)) := by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let geom:=AFParameterGeometry.geometry C L
  let as:=AFParameterGeometry.sites N C L
  let fs:=AFParameterStart.init G s A C L
  let es:=parameterEvents G s A C L
  let cs:=geometryCalls C xs es geom
  let gs:=es.map StageEvent.groups
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L shape
  change (xs.map SchedUnit.w).sum≤N at mass
  change xs.length≤N at ulen
  have plan:SitePlan C xs wins len 0 as:=AFParameterGeometry.source_plan vs va L shape C
  have val:=parameter_source_valid G vs ns va ha nmax C hc L shape
  have lead:=AFParameterStart.init_bounds G s A C L
  have init:=AFParameterStart.entries_size G s A C
  have kep:=parameter_kept_bound N C hc xs wins len geom as plan fs [] val.1 mass th ulen win
    (fun e em hp=>(val.2.2 e em).2.2.2.2 hp)
  have ef:(es.map StageEvent.index=List.range' 0 as.length ∧ es.map (fun e=>e.groups.P)=as.map SiteArgs.P ∧ es.map (fun e=>e.groups.J+e.groups.r)=as.map (fun a=>a.J+a.r)):=exact_event_fields C xs wins geom 0 as fs []
  have el:es.length=as.length:=exact_event_length C xs wins geom 0 as fs []
  have pf:=site_plan_fields C xs wins len 0 as plan
  have pl:as.length≤xs.length := by by_cases z:as=[];simp [z];have h:=pf.1 z;omega
  have w1:(as.map SiteArgs.P).sum≤(siteWidths C xs wins).sum:=by
    rw [pf.2.1];exact sublist_nat_sum ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have w2:=sublist_nat_sum (((List.take_sublist as.length (xs.drop 0)).trans (List.drop_sublist 0 xs)).map SchedUnit.w)
  have ww:=width_parameter N C xs wins hc mass th len ulen win
  have gok:∀ g∈gs,g.ok C:=by intro g gm;obtain ⟨e,em,rfl⟩:=List.mem_map.mp gm;exact (val.2.2 e em).2.1
  have rCap:=ordinary_rows_parameter N C gs gok
    (by unfold gs;rw [List.map_map];change (es.map (fun e=>e.groups.P)).sum≤_;rw [ef.2.1];omega)
    (by unfold gs;rw [List.map_map];change (es.map (fun e=>e.groups.J+e.groups.r)).sum≤_;rw [ef.2.2];have z:=pf.2.2;omega)
    (by unfold gs;rw [List.length_map,el];omega)
  unfold gs at rCap
  rw [List.map_map] at rCap
  have U1 : N*(C+1)≤(N+1)*(C+1) := Nat.mul_le_mul_right _ (by omega)
  have U2 : (C+1)*(C+1)≤(N+1)*(C+1) := Nat.mul_le_mul_right _ (by omega)
  have iCap:(es.map fun e=>e.kept.length).sum≤16000*((N+1)*(C+1)):=by
    change (es.map fun e=>e.kept.length).sum≤15912*N*(C+1)+fs.length at kep
    have f:fs.length≤60*(C+1)*(C+1):=lead.2.1
    rw [Nat.mul_assoc] at kep f
    omega
  have rowsCap:(es.map fun e=>e.groups.rowBill).sum+AFParameterStart.leadingRows G s A C L≤31977*((N+1)*(C+1)):=by
    change (es.map fun e=>e.groups.rowBill).sum≤31941*N*(C+1) at rCap
    have l:=lead.2.2
    rw [Nat.mul_assoc] at rCap l
    omega
  have inCap:(AFParameterStart.entries G s A C).length≤3*((N+1)*(C+1)):=by
    rw [Nat.mul_assoc] at init
    omega
  have ord:=make_literal N C _ _ _ iCap rowsCap inCap
  have tickets:cs.map TicketCall.ticket=actualPropagateTickets C xs (activeTicket C xs es):=geometry_calls_exact C xs es geom
  have nd:(cs.map TicketCall.ticket).Nodup:=by rw [tickets];exact actual_propagate_nodup C xs _
  have sub:∀ c∈cs,c.ticket∈allTickets C xs:=by
    intro c cm
    have e:c.ticket∈cs.map TicketCall.ticket:=List.mem_map.mpr ⟨c,cm,rfl⟩
    rw [tickets] at e
    exact ((actual_propagate_iff C xs _ c.ticket).mp e).1
  have co:∀ c∈cs,c.ok C wins:=parameter_source_ticket_calls G vs ns va ha nmax C hc L shape
  have ⟨sr,sc,sok⟩:=actual_ticket_parameter N C xs wins hc mass th len ulen win cs nd sub co
  have m:=main_parameter_bound N C xs wins hc mass th ulen pos win len _ ord _ sok sr sc
  have a:=entry_parameter_bound G A vs ns C hc
  unfold parameterCharge
  change entryParameter G A s C+mainParameter N C xs wins (makeLedger N C (es.map fun e=>e.kept.length).sum ((es.map fun e=>e.groups.rowBill).sum+AFParameterStart.leadingRows G s A C L) (AFParameterStart.entries G s A C).length) (cs.flatMap TicketCall.calls)≤50000000*((N+1)*(C+1))
  change entryParameter G A s C≤4700*((N+1)*(C+1)) at a
  omega

#print axioms entry_parameter_bound
#print axioms parameter_charge_exact
end AFParameterFinalCharge

