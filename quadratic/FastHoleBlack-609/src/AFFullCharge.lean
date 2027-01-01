import AFMainLoopCounts
import AFSelectorCharge
namespace P2775Temporal.AFBridge

-- Per-station actual 2z, 2/3 release choices (five total); exact()
-- at most eight times for direct=7, otherwise at most three. Two curve
-- offers per choice. Corridor does at most eight exact writes + one curve.
structure OrdinaryLoopLedger where
  input : Nat
  rows : Nat
  initInput : Nat
  chainInput : Nat
  curveColumns : Nat
  directOffers : Nat
  probes : Nat
  radix : Nat
deriving DecidableEq, Repr

def OrdinaryLoopLedger.literalBounds (n : Nat) (a : OrdinaryLoopLedger) : Prop :=
  a.input≤16000*(n+1)*(n+1) ∧
  a.rows≤31977*(n+1)*(n+1) ∧
  a.initInput≤3*(n+1)*(n+1) ∧
  a.chainInput≤40*a.input+4*a.rows+a.initInput ∧
  a.curveColumns≤10*a.input+a.chainInput ∧
  a.directOffers≤40*a.input+8*a.chainInput+4*a.rows ∧
  a.probes≤37*a.rows+25*a.curveColumns ∧
  a.radix≤10*a.curveColumns+128*(n+1)*(n+1)

def OrdinaryLoopLedger.bill (a : OrdinaryLoopLedger) :=
  a.input+a.chainInput+a.directOffers+a.probes+a.radix

theorem ordinary_loop_bill (n : Nat) (a : OrdinaryLoopLedger) (h : a.literalBounds n) :
    a.bill≤42000000*(n+1)*(n+1) := by
  obtain ⟨i,r,e,c,col,o,p,rad⟩:=h
  rw [Nat.mul_assoc] at i r e rad ⊢
  unfold OrdinaryLoopLedger.bill
  omega

theorem ordinary_rows_with_initial (n : Nat) (ss : List OrdinaryGroups)
    (ok : ∀ s∈ss,s.ok n)
    (p : (ss.map OrdinaryGroups.P).sum≤883*n)
    (w : (ss.map (fun s=>s.J+s.r)).sum≤n) (len : ss.length≤n)
    (initial : Nat) (initBound : initial≤36*(n+1)*(n+1)) :
    (ss.map OrdinaryGroups.rowBill).sum+initial≤31977*(n+1)*(n+1) := by
  have e:=ordinary_rows_total n ss ok p w len
  have h:=Nat.mul_le_mul_right (n+1) (show n≤n+1 by omega)
  have h':=Nat.mul_le_mul_left 31941 h
  rw [Nat.mul_assoc] at e initBound ⊢
  omega

theorem ordinary_input_with_initial (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (len : wins.length=xs.length) (ulen : xs.length≤n) (w : wins.sum≤6*n)
    (fs : List (List Label)) (h : BandSchedule n (siteWidths n xs wins) fs)
    (initial : Nat) (initBound : initial≤63*(n+1)*(n+1)) :
    (fs.map List.length).sum+initial≤16000*(n+1)*(n+1) := by
  have e:=entire_ordinary_inputs n xs wins m th len ulen w fs h
  have q:=Nat.mul_le_mul_right (n+1) (show n≤n+1 by omega)
  have q':=Nat.mul_le_mul_left 15912 q
  rw [Nat.mul_assoc] at e initBound ⊢
  omega

-- Setup: every scale scans all units/zeroes an ends vector. The budget
-- loop is paid by sum B, the inventory spans by the total scheduled loop.
def setupBill (n : Nat) (xs : List SchedUnit) :=
  5*xs.length*(scaleList n).length+
  ((scaleList n).map (budget n)).sum+
  ((scaleList n).map fun K=>scheduledAt n K xs).sum+
  80*n

theorem setup_bill_bound (n : Nat) (xs : List SchedUnit)
    (m : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (len : xs.length≤n) :
    setupBill n xs≤852*(n+1)*(n+1) := by
  have a:=Nat.mul_le_mul (Nat.mul_le_mul_left 5 len) (scale_length n)
  have b:=budget_sum n
  have c:=scheduled_total n xs m th
  have f : 5*n*(2*n)=10*(n*n) := by
    calc
      _=(5*2)*(n*n):=by ac_rfl
      _=_:=rfl
  rw [f] at a
  have d: n*n≤(n+1)*(n+1) := Nat.mul_le_mul (by omega) (by omega)
  have g: n≤(n+1)*(n+1) := by
    have t:=Nat.mul_le_mul (show n≤n+1 by omega) (show 1≤n+1 by omega)
    simpa using t
  unfold setupBill
  simp only [Nat.mul_assoc] at a ⊢
  omega

def sharedProxy (n : Nat) (xs : List SchedUnit) (wins : List Nat) :=
  ((scaleList n).map fun K=>((scheduleRun K (budget n K) xs).blocks.map
     (fun b=>buildPast b+buildWindow wins b)).sum).sum

def allParkingProxy (n : Nat) (xs : List SchedUnit) :=
  ((scaleList n).map fun K=>spanWidth n K*((scheduleRun K (budget n K) xs).blocks.map
      (fun b=>10*(n+b.weight+1))).sum).sum

-- Final arithmetic composition of all real-phase charge functions:
-- the separate semantic correspondence obligations are not hidden here.
def mainCharge (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (ordinary : OrdinaryLoopLedger) (seg : List SelectCharge) :=
  setupBill n xs+sharedProxy n xs wins+allParkingProxy n xs+
  ordinary.bill+(seg.map SelectCharge.probes).sum+
  16*(seg.map SelectCharge.rows).sum+10*n*(n+1)

theorem main_charge_bound (n : Nat) (xs : List SchedUnit) (wins : List Nat)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen : xs.length≤n) (positive : ∀ u∈xs,1≤u.w)
    (win : wins.sum≤6*n) (wl : wins.length=xs.length)
    (ordinary : OrdinaryLoopLedger) (ord : ordinary.literalBounds n)
    (seg : List SelectCharge) (sok : ∀ s∈seg,s.ok)
    (sr : (seg.map SelectCharge.rows).sum≤908*n*n)
    (sc : (seg.map SelectCharge.cols).sum≤265356*n*(n+1)) :
    mainCharge n xs wins ordinary seg≤49000000*(n+1)*(n+1) := by
  have a:=setup_bill_bound n xs mass th ulen
  have b:=entire_shared_rows n xs wins mass positive win wl
  change sharedProxy n xs wins≤36*n*n at b
  have c:=all_parking_proxy_bound n xs mass th
  change allParkingProxy n xs≤7600*n*(n+1) at c
  have d:=ordinary_loop_bill n ordinary ord
  have e:=segment_select_charge n seg sok sr sc
  have mono1:n*n≤(n+1)*(n+1) := Nat.mul_le_mul (by omega) (by omega)
  have mono2:n*(n+1)≤(n+1)*(n+1) := Nat.mul_le_mul_right _ (by omega)
  unfold mainCharge
  rw [Nat.mul_assoc] at a b c d e sr ⊢
  rw [Nat.mul_assoc 49000000]
  omega

open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

theorem full_charge_bound (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (n : Nat) (nEq : n=T.vertices.length)
    (xs : List SchedUnit) (wins : List Nat)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen : xs.length≤n) (positive : ∀ u∈xs,1≤u.w)
    (win : wins.sum≤6*n) (wl : wins.length=xs.length)
    (ordinary : OrdinaryLoopLedger) (ord : ordinary.literalBounds n)
    (seg : List SelectCharge) (sok : ∀ s∈seg,s.ok)
    (sr : (seg.map SelectCharge.rows).sum≤908*n*n)
    (sc : (seg.map SelectCharge.cols).sum≤265356*n*(n+1)) :
    entranceFullCharge G s A+mainCharge n xs wins ordinary seg≤
      50000000*(n+3)*(n+3) := by
  have a:=entire_entrance_charge G vs ns va ha
  rw [←nEq] at a
  have b:=main_charge_bound n xs wins mass th ulen positive win wl ordinary ord seg sok sr sc
  have m : (n+1)*(n+1)≤(n+3)*(n+3) := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_assoc] at a b ⊢
  omega

#print axioms ordinary_loop_bill
#print axioms ordinary_rows_with_initial
#print axioms ordinary_input_with_initial
#print axioms setup_bill_bound
#print axioms main_charge_bound
#print axioms full_charge_bound

def makeOrdinaryLedger (n input rows init : Nat) : OrdinaryLoopLedger :=
  let chain:=40*input+4*rows+init
  let cols:=10*input+chain
  ⟨input,rows,init,chain,cols,40*input+8*chain+4*rows,
   37*rows+25*cols,10*cols+128*(n+1)*(n+1)⟩

theorem made_ordinary_literal (n input rows init : Nat)
    (a : input≤16000*(n+1)*(n+1))
    (b : rows≤31977*(n+1)*(n+1))
    (c : init≤3*(n+1)*(n+1)) :
    (makeOrdinaryLedger n input rows init).literalBounds n := by
  unfold makeOrdinaryLedger OrdinaryLoopLedger.literalBounds
  dsimp only
  exact ⟨a,b,c,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

-- A concrete finite ledger version of the complete quadratic charge:
-- no separate assumptions for the aggregate ordinary input/row count or
-- total segment row/column count; compute them from the exact scheduler
-- and the local source-loop conditions.
theorem full_charge_from_ledgers (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (n : Nat) (nEq : n=T.vertices.length)
    (xs : List SchedUnit) (wins : List Nat)
    (mass : (xs.map SchedUnit.w).sum≤n) (th : (xs.map SchedUnit.T).sum≤88*n)
    (ulen : xs.length≤n) (positive : ∀ u∈xs,1≤u.w)
    (win : wins.sum≤6*n) (wl : wins.length=xs.length)
    (fs : List (List Label)) (fb : BandSchedule n (siteWidths n xs wins) fs)
    (ss : List OrdinaryGroups) (ok : ∀ s∈ss,s.ok n)
    (ps : ss.map OrdinaryGroups.P=siteWidths n xs wins)
    (wr : (ss.map (fun s=>s.J+s.r)).sum≤n)
    (initIn initRows init : Nat)
    (ib : initIn≤63*(n+1)*(n+1))
    (ir : initRows≤36*(n+1)*(n+1))
    (ii : init≤3*(n+1)*(n+1))
    (cs : List TicketCall) (nd : (cs.map TicketCall.ticket).Nodup)
    (sub : ∀ c∈cs,c.ticket∈allTickets n xs) (co : ∀ c∈cs,c.ok n wins) :
    let input:=(fs.map List.length).sum+initIn
    let rows:=(ss.map OrdinaryGroups.rowBill).sum+initRows
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)≤50000000*(n+3)*(n+3) := by
  have bw:=width_sum n xs wins mass th wl ulen win
  have p : (ss.map OrdinaryGroups.P).sum≤883*n := by rw [ps]; exact bw.1
  have l : ss.length≤n := by
    have e:=congrArg List.length ps
    rw [List.length_map,bw.2] at e
    omega
  have i:=ordinary_input_with_initial n xs wins mass th wl ulen win fs fb initIn ib
  have r:=ordinary_rows_with_initial n ss ok p wr l initRows ir
  have ob:=made_ordinary_literal n _ _ _ i r ii
  have t:=actual_ticket_calls n xs wins mass th wl ulen win cs nd sub co
  exact full_charge_bound G vs ns va ha n nEq xs wins mass th ulen positive win wl
    _ ob _ t.2.2 t.1 t.2.1

#print axioms made_ordinary_literal
#print axioms full_charge_from_ledgers

end P2775Temporal.AFBridge