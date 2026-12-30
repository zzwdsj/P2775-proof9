import FinalIntegrationTests
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def observedGrid (j : Job T W) (x : Ticket) (r z : Pay) : Grid :=
  let v := actualBins j x
  let d := x.2.h-1
  let l := route v d r z
  ⟨selectRow true l,selectRow false l,(price v d x.2.base r z).2.toNat,payFront r z,x.2.need⟩

theorem grid_eq (j : Job T W) {x : Ticket} (m : x∈tickets j) (r z : Pay) :
    actualBins j x=nativeBins j x ∧ observedGrid j x r z=
      paymentGrid (nativeBins j x) (x.2.h-1) x.2.base r z x.2.need := by
  have h := (ticket_values j m).2.1.trans (bins_eq j m).symm
  exact ⟨h,by simp only [observedGrid,routed,price_val,h,paymentGrid]⟩
#print axioms grid_eq

def firstGuard (j : Job T W) (x : Ticket) (r z : Pay) :=
  allowedTest (atTicket j x).sizeG (j.adj.otherSize W.holes W.robot x.2.y (x.2.h-1))
    (x.2.h-1) r z

def pairCharge (j : Job T W) (a : ForwardTables) (B : Nat) (x : Ticket) (r z : Pay) :=
  let v := actualBins j x
  if (firstGuard j x r z).2 then
    if (fitsTest v r z).2 then
      let k := payCounts r z
      let q := observedGrid j x r z
      let R := q.ready.length
      let L := q.locked.length
      24+(v.G.take k.cg).length+(v.S.take k.cs).length+(v.Y.take k.cy).length+
        if q.price+q.c>B then 0 else life 0 R+life 0 L+R+L+8+prefixFee R+prefixFee L+
          trialCharge q a (initWidth T W.robot W.holes) B
    else 4
  else 4

theorem pair_projection (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {x : Ticket} (m : x∈tickets j) {B : Nat} (bud : B≤infCost) (r z : Pay) :
    let d := x.2.h-1
    let v := actualBins j x
    let q := observedGrid j x r z
    let M := initWidth T W.robot W.holes
    pairCharge j a B x r z=pairFee j B x r z ∧
    LocalSpace j (forkSpace T.vertices.length+gridSpace q.ready.length q.locked.length) ∧
    ((firstGuard j x r z).2=true → (fitsTest v r z).2=true →
      Index (indexPay r) 5 ∧ Index (indexPay z) 5 ∧
      (uTable d)[indexPay r]?=some (payU d r) ∧ (sTable d)[indexPay z]?=some (payS d z) ∧
      Machine (payU d r+payS d z) ∧ PaySafe v d x.2.base r z ∧
      GridSafe a (rows T W.robot W.holes) M q) := by
  intro d v q M
  obtain ⟨hv,hq⟩ := grid_eq j m r z
  have two : 2≤T.vertices.length := distinct_length (l:=[W.robot,T.root])
    (by simp [j.ns]) (by simp [show W.robot∈T.vertices from j.vs,T.root_mem])
  have width : M≤T.vertices.length := by
    have := (capacity_totals j.vs j.va).1
    unfold M initWidth
    omega
  have small : q.c≤T.vertices.length := Nat.le_trans (counters r z).2.2.2.2.2.1 two
  refine ⟨?_,?_,?_⟩
  · have tr := trial_eq q u width small bud
    unfold q M at tr
    rw [hq] at tr
    simp only [pairCharge,firstGuard,atTicket,hv,hq,pairFee,filledFee]
    split
    · rename_i ok
      have legal := (allowed_val ..).mp ok
      split
      · rename_i fit
        have fits := (fits_val ..).mp fit
        rw [if_pos (And.intro legal fits)]
        obtain ⟨g,s,y⟩ := fits
        simp only [hv,hq,tr,List.length_take,Nat.min_eq_left g,Nat.min_eq_left s,Nat.min_eq_left y]
      · rename_i fail
        rw [if_neg (fun h => fail ((fits_val ..).mpr h.2))]
    · rename_i fail
      rw [if_neg (fun h => fail ((allowed_val ..).mpr h.1))]
  · unfold q
    rw [hq]
    exact .pay x m r z
  · intro ok fit
    have code_eq (p : Pay) : indexPay p=Phys.code p := by cases p <;> rfl
    have idx (p : Pay) : Index (indexPay p) 5 := by
      rw [code_eq]; have := (counters p p).1; unfold Index; omega
    obtain ⟨_,_,hd,_,_,_,_,_,all⟩ := actual_pay j u m
    obtain ⟨e,f⟩ := pay_reads d r z
    have off := (offsets hd r z).2.2.2.2.2.2
    refine ⟨idx r,idx z,e,f,off,?_⟩
    unfold q v at *
    rw [hv] at fit
    rw [hv,hq]
    exact (all r z).2.2 ((allowed_val ..).mp ok) ((fits_val ..).mp fit)
#print axioms pair_projection
end P2775Temporal.Scan.FinalIntegration
