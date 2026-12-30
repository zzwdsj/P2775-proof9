import FinalIntegrationCache
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- 'copy' constructs the range, 'shift' is the in-place insert-at-begin work.
-- A moving reallocation constructs before destroying the old elements.
inductive LifeOp where
  | create (copy : Nat)
  | relocate (oldCap newCap size : Nat)
  | append
  | destroy (size : Nat)
  | shift (size : Nat)
  | sort (size : Nat)

def debit : LifeOp → Nat
  | .create m | .destroy m => 1+m
  | .relocate _ _ m => 2*m
  | .append => 1
  | .shift m => m
  | .sort m => sortCharge m

def growOne (s : Vec) : List LifeOp :=
  (if s.size<s.cap then [] else [.relocate s.cap s.push.cap s.size])++[.append]

def growMany (s : Vec) : Nat → List LifeOp
  | 0 => []
  | k+1 => growMany s k ++ growOne (s.batch k)

def lifetime (a b : Nat) : List LifeOp :=
  .create a :: (growMany ⟨a,a,0⟩ b ++ [.destroy (a+b)])

theorem movement (s : Vec) (k : Nat) :
    ((growMany s k).map debit).sum+2*s.moved=k+2*(s.batch k).moved := by
  induction k with
  | zero => simp [growMany,Vec.batch]
  | succ k ih =>
    rw [growMany,List.map_append,sum_append,Vec.batch]
    unfold growOne
    split <;> rename_i h <;> simp [debit,Vec.push,h] <;> omega
#print axioms movement

theorem life_eq (a b : Nat) : ((lifetime a b).map debit).sum=life a b := by
  have h := movement ⟨a,a,0⟩ b
  simp only [lifetime,List.map_cons,List.map_append,sum_append,List.map_nil,List.sum_cons,
    List.sum_nil,debit,life,Phys.fresh] at *
  omega
#print axioms life_eq

def capacityAt (a k : Nat) :=
  let s := Phys.fresh a k
  if s.size<s.cap then s.cap else s.cap+s.push.cap

theorem growth_peak (a b k : Nat) (h : k<b) : capacityAt a k≤4*(a+b) := by
  have e := (vector_life a b).2 k (k+1) (by omega) h
  change (Phys.fresh a k).cap+(Phys.fresh a k).push.cap≤_ at e
  unfold capacityAt
  dsimp only
  split <;> omega
#print axioms growth_peak

def moveCharge (f o : List Nat) (m extra : Nat) :=
  let out := (f.length:Int)-m
  if 0≤out then
    (f.take out.toNat).length+1+((lifetime (f.drop out.toNat).length extra).map debit).sum
  else
    let copied := (o.take (-out).toNat).length
    copied+1+((lifetime f.length (copied+extra)).map debit).sum+sortCharge (f.length+copied)

theorem move_eq (f o : List Nat) (m extra : Nat) (fit : m≤f.length+o.length) :
    moveCharge f o m extra=adjustFee f.length m extra := by
  simp only [moveCharge,life_eq,adjustFee,List.length_take,List.length_drop]
  split
  · rename_i h
    rw [if_neg (by omega : ¬f.length<m)]
    simp only [show min (((f.length:Int)-m).toNat) f.length=f.length-m by omega,
      show f.length-((f.length:Int)-m).toNat=min f.length m by omega,
      show m-f.length=0 by omega,Nat.zero_add,Nat.add_zero]
  · rename_i h
    rw [if_pos (by omega : f.length<m)]
    simp only [show min (-((f.length:Int)-m)).toNat o.length=m-f.length by omega,
      show min f.length m=f.length by omega,show f.length+(m-f.length)=m by omega,
      show f.length-m=0 by omega,Nat.zero_add]
#print axioms move_eq

def ticketCharge (j : Job T W) (B : Nat) (x : Ticket) :=
  let b := atTicket j x
  let i := x.2.m-1
  if x.1>B then 1 else
    let yy := (adjust "yy" b.yf b.yo i x.1).2.2
    10+moveCharge b.yf b.yo i 1+(yy.length+debit (.shift yy.length))+
      moveCharge b.gf b.go x.2.g 0

theorem ticket_eq (j : Job T W) {x : Ticket} (m : x∈tickets j) (B : Nat) :
    ticketCharge j B x=ticketFee j B x ∧ AdjustedOK (atTicket j x) x := by
  have h := (native_adjust j x m).2.2
  refine ⟨?_,h⟩
  have y := (adjust_reads _ _ _ h.1).2.2
  simp only [ticketCharge,ticketFee,adjust_val,y,debit,move_eq _ _ _ 1 h.1,
    move_eq _ _ _ 0 h.2.1,Nat.two_mul]
#print axioms ticket_eq

theorem sweep_cap (M : Nat) (v : Nat → Nat) (ts : List EntryState) (i : Nat)
    (s : TraceFinal.Caps) :
    replayCapacity (TraceFinal.sweep M v ts i).1 s=
      ⟨s.cur.batch (TraceFinal.sweep M v ts i).2.length,s.rows⟩ := by
  induction ts generalizing i s with
  | nil => rfl
  | cons t ts ih =>
    rw [TraceFinal.sweep]
    split
    · simp only [capacity_append,List.length_cons]
      have h := ih (i+1) ⟨s.cur.batch 1,s.rows⟩
      simp only [batch_add,Nat.add_comm 1] at h
      exact h
    · exact ih i s
#print axioms sweep_cap
end P2775Temporal.Scan.FinalIntegration
