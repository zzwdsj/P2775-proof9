import AFParamEntry
import OptimalCappedBudget
import AFSourceSlice
namespace AFParameterTotal
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open AFParamSchedule AFParamRows AFParamCharge AFParamEntry

def makeLedger (N C input rows init : Nat) : OrdinaryLoopLedger :=
  let chain:=40*input+4*rows+init
  let cols:=10*input+chain
  ⟨input,rows,init,chain,cols,40*input+8*chain+4*rows,
   37*rows+25*cols,10*cols+128*((N+1)*(C+1))⟩

theorem make_literal (N C input rows init : Nat)
    (hI:input≤16000*((N+1)*(C+1)))
    (hR:rows≤31977*((N+1)*(C+1)))
    (hInit:init≤3*((N+1)*(C+1))) :
    literalParameter N C (makeLedger N C input rows init) := by
  simp [literalParameter,makeLedger,hI,hR,hInit]

theorem param_inputs_with_lead (N C : Nat) (xs : List SchedUnit) (wins : List Nat)
    (cap:C≤N) (mass:(xs.map SchedUnit.w).sum≤N)
    (th:(xs.map SchedUnit.T).sum≤88*N) (wl:wins.length=xs.length)
    (ulen:xs.length≤N) (wh:wins.sum≤6*N)
    (fs:List (List AFBridge.Label)) (bands:BandSchedule C (siteWidths C xs wins) fs)
    (lead:Nat) (hlead:lead≤63*((C+1)*(C+1))) :
    (fs.map List.length).sum+lead≤16000*((N+1)*(C+1)) := by
  have b:=ordinary_input_parameter N C xs wins cap mass th wl ulen wh fs bands
  have u1 : N*(C+1)≤(N+1)*(C+1) := Nat.mul_le_mul_right _ (by omega)
  have u2 : (C+1)*(C+1)≤(N+1)*(C+1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_assoc] at b
  omega

theorem param_rows_with_lead (N C : Nat) (groups:List OrdinaryGroups)
    (cap:C≤N) (ok:∀ s∈groups,s.ok C)
    (p:(groups.map OrdinaryGroups.P).sum≤883*N)
    (w:(groups.map fun s=>s.J+s.r).sum≤N) (n:groups.length≤N)
    (lead:Nat) (hlead:lead≤36*((C+1)*(C+1))) :
    (groups.map OrdinaryGroups.rowBill).sum+lead≤31977*((N+1)*(C+1)) := by
  have b:=ordinary_rows_parameter N C groups ok p w n
  have u1 : N*(C+1)≤(N+1)*(C+1) := Nat.mul_le_mul_right _ (by omega)
  have u2 : (C+1)*(C+1)≤(N+1)*(C+1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_assoc] at b
  omega

-- Actual physical layout supplies its geometry. Explicit finite execution
-- interfaces (source arm identity/eligibility, ordinary retained bands and
-- groups, unique actual segment calls) remain visible, not hidden in a
-- claim that the parameterized C++ program has already been verified.
theorem source_parameter_work {T:RootedTree} {W:World}
    (G:Scan.Adj T) (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes)
    (L:AFSourceLayout.Layout) (shape:L.rows=Scan.rows T W.robot W.holes)
    (arms:List ArmWindow) (nd:(arms.map ArmWindow.seed).Nodup)
    (sub:∀ a∈arms,a.seed∈afSeeds G W.robot)
    (armOK:∀ a∈arms,a.ok T W.robot (OptimalCappedBudget.cap G W))
    (fs:List (List AFBridge.Label))
    (bands:BandSchedule (OptimalCappedBudget.cap G W)
      (siteWidths (OptimalCappedBudget.cap G W) (layoutSchedule T.vertices.length L) (layoutWins L)) fs)
    (groups:List OrdinaryGroups)
    (groupOK:∀ s∈groups,s.ok (OptimalCappedBudget.cap G W))
    (p:(groups.map OrdinaryGroups.P).sum≤883*T.vertices.length)
    (w:(groups.map fun s=>s.J+s.r).sum≤T.vertices.length)
    (gn:groups.length≤T.vertices.length)
    (leadInput leadRows initial:Nat)
    (il:leadInput≤63*((OptimalCappedBudget.cap G W+1)*(OptimalCappedBudget.cap G W+1)))
    (rl:leadRows≤36*((OptimalCappedBudget.cap G W+1)*(OptimalCappedBudget.cap G W+1)))
    (el:initial≤3*((OptimalCappedBudget.cap G W+1)*(OptimalCappedBudget.cap G W+1)))
    (cs:List TicketCall) (unique:(cs.map TicketCall.ticket).Nodup)
    (belongs:∀ c∈cs,c.ticket∈allTickets (OptimalCappedBudget.cap G W) (layoutSchedule T.vertices.length L))
    (callOK:∀ c∈cs,c.ok (OptimalCappedBudget.cap G W) (layoutWins L)) :
    let N:=T.vertices.length
    let C:=OptimalCappedBudget.cap G W
    let xs:=layoutSchedule N L
    let wins:=layoutWins L
    let ordinary:=makeLedger N C ((fs.map List.length).sum+leadInput)
      ((groups.map OrdinaryGroups.rowBill).sum+leadRows) initial
    staticEntryProxy G W.robot W.holes C arms+
    mainParameter N C xs wins ordinary (cs.flatMap TicketCall.calls)
      ≤50000000*((N+1)*(C+1)) := by
  let N:=T.vertices.length
  let C:=OptimalCappedBudget.cap G W
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  have hc:C≤N := by unfold C OptimalCappedBudget.cap OptimalBlackCap.M; exact Nat.min_le_left _ _
  have real:=layout_schedule_real_bounds vs va L shape
  change wins.length=xs.length ∧ (xs.map SchedUnit.w).sum≤N ∧
    (xs.map SchedUnit.T).sum≤88*N ∧ xs.length≤N ∧ wins.sum≤6*N ∧
    (∀ u∈xs,1≤u.w) ∧ _ at real
  obtain ⟨wl,mass,th,len,wh,pos,_⟩:=real
  have a:=static_entry_parameter (A:=W.holes) G vs ns C hc arms nd sub armOK
  have h1:=param_inputs_with_lead N C xs wins hc mass th wl len wh fs bands leadInput il
  have h2:=param_rows_with_lead N C groups hc groupOK p w gn leadRows rl
  have h3:initial≤3*((N+1)*(C+1)) := Nat.le_trans el
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  let ord:=makeLedger N C ((fs.map List.length).sum+leadInput)
    ((groups.map OrdinaryGroups.rowBill).sum+leadRows) initial
  have ho:=make_literal N C _ _ _ h1 h2 h3
  have ⟨sr,sc,sok⟩:=actual_ticket_parameter N C xs wins hc mass th wl len wh cs unique belongs callOK
  have b:=main_parameter_bound N C xs wins hc mass th len pos wh wl ord ho (cs.flatMap TicketCall.calls) sok sr sc
  change staticEntryProxy G W.robot W.holes C arms+mainParameter N C xs wins ord (cs.flatMap TicketCall.calls)≤50000000*((N+1)*(C+1))
  change staticEntryProxy G W.robot W.holes C arms≤4500*((N+1)*(C+1)) at a
  omega

#print axioms make_literal
#print axioms param_inputs_with_lead
#print axioms param_rows_with_lead
#print axioms source_parameter_work
end AFParameterTotal

