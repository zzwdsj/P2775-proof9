import CostFinalPeak
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

theorem sum_scaled {α : Type} (l : List α) (f g : α → Nat) (k : Nat)
    (h : ∀ x∈l, f x≤k*g x) : (l.map f).sum≤k*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x (.head _)) (ih fun y m => h y (.tail _ m))
#print axioms sum_scaled

-- Passed outer tests each start a fresh inner loop. For each inner
-- iteration count the test, lower and offer, including an extra last test
-- even after a lower-bound break. No inner charge for a failed outer test.
def trialFee (d : Grid) (M B : Nat) (rs : List Layer) :=
  let outer := d.as.takeWhile (d.outer M B)
  outer.length+1+(outer.map fun i =>
    let q := (d.ls.takeWhile (d.inner M B rs i)).length
    (q+1)+(q+1)+q).sum

theorem trial_fee (d : Grid) (M B : Nat) (rs : List Layer) :
    trialFee d M B rs≤3*gridVisits d M B rs := by
  let f := fun i => (d.ls.takeWhile (d.inner M B rs i)).length
  have := sum_scaled (d.as.takeWhile (d.outer M B)) (fun i => (f i+1)+(f i+1)+f i)
    (fun i => f i+1) 3 (by intro i _; dsimp only; omega)
  dsimp only [f,trialFee,gridVisits] at *
  omega
#print axioms trial_fee

def filledFee (d : Grid) (M B : Nat) (rs : List Layer) :=
  let a := d.ready.length
  let l := d.locked.length
  life 0 a+life 0 l+a+l+8+prefixFee a+prefixFee l+trialFee d M B rs

theorem filled_fee (d : Grid) (M B : Nat) (rs : List Layer) :
    32+filledFee d M B rs≤16*gridCharge d M B rs := by
  have := trial_fee d M B rs
  have := (vector_life 0 d.ready.length).1
  have := (vector_life 0 d.locked.length).1
  have := (prefix_life d.ready.length).1
  have := (prefix_life d.locked.length).1
  dsimp only [filledFee,gridCharge]
  omega
#print axioms filled_fee

local instance (p q d : Nat) (r z : Pay) : Decidable (cppAllowed p q d r z) := by
  unfold cppAllowed; infer_instance
local instance (v : Bins) (k : P2775Temporal.Counts) : Decidable (v.fits k) := by
  unfold Bins.fits; infer_instance

-- Include fixed pay array writes, three exits, r/z tests, price and guards.
def pairFee (j : Job T W) (B : Nat) (x : Ticket) (r z : Pay) :=
  let t := x.2
  let v := nativeBins j x
  let d := t.h-1
  let b := j.adj.vectors W.holes (ascent T t.y 1) t.y
  let k := payCounts r z
  if cppAllowed b.sizeG (j.adj.otherSize W.holes W.robot t.y d) d r z ∧ v.fits k then
    let q := paymentGrid v d t.base r z t.need
    24+k.cg+k.cs+k.cy+(if q.price+q.c>B then 0 else
      filledFee q (initWidth T W.robot W.holes) B (rows T W.robot W.holes))
  else 4

theorem pair_fee (j : Job T W) (B : Nat) (x : Ticket) (m : x∈tickets j) (r z : Pay) :
    pairFee j B x r z≤16*actualGrid j B x r z := by
  have hp := (grid_native j m r z B).1
  rw [← hp]
  let q := paymentGrid (nativeBins j x) (x.2.h-1) x.2.base r z x.2.need
  have h := filled_fee q (initWidth T W.robot W.holes) B (rows T W.robot W.holes)
  have k : (payCounts r z).cg+(payCounts r z).cs+(payCounts r z).cy≤6 := by
    cases r <;> cases z <;> decide
  dsimp only [q,pairFee] at *
  split
  · split <;> omega
  omega
#print axioms pair_fee

def allPairsFee (j : Job T W) (B : Nat) (x : Ticket) :=
  if x.1>B then 0 else
    (payments.map fun r => (payments.map (pairFee j B x r)).sum).sum

theorem pairs_fee (j : Job T W) (B : Nat) :
    ((tickets j).map (allPairsFee j B)).sum≤16*paymentsCost j B := by
  apply sum_scaled
  intro x m
  unfold allPairsFee
  split
  · exact Nat.zero_le _
  apply sum_scaled
  intro r _
  exact sum_scaled _ _ _ _ fun z _ => pair_fee j B x m r z
#print axioms pairs_fee
end P2775Temporal.Scan.Phys
