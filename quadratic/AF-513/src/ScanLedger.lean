import LastLayer
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

def atLevel (f : Nat → Nat) (L : List Nat) (i : Nat) :=
  L.countP fun x => decide (f x=i)

theorem past_step (f : Nat → Nat) (L : List Nat) (i : Nat) :
    L.countP (past f (i+1))=L.countP (past f i)+atLevel f L (i+1) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [atLevel,List.countP_cons,past,decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> omega
#print axioms past_step

theorem balance_step (f : Nat → Nat) (X Y : List Nat) (i : Nat) :
    balanceAt f X Y (i+1)=balanceAt f X Y i + atLevel f X (i+1) - atLevel f Y (i+1) := by
  rw [balanceAt,balanceAt,past_step,past_step]
  omega
#print axioms balance_step

structure Ledger where
  f : Nat → Nat
  X : List Nat
  Y : List Nat
  emit : List Nat
  use : List Nat
  loans : Nat
  stock : Nat

def Ledger.init (B : Ledger) (i : Nat) := balanceAt B.f B.X B.Y i - B.loans
def Ledger.rel (B : Ledger) (i : Nat) := balanceAt B.f B.emit B.use i + B.stock

structure Ledger.Reads (B : Ledger) (i : Nat) (t : EntryState) : Prop where
  initial : t.b=B.init i
  releases : (t.a : Int)+t.l=B.rel i

-- Alignment asks only for local multiplicities, never for the price or the outgoing balances.
structure Ledger.Local (B : Ledger) (e : Receipt) : Prop where
  source : atLevel B.f B.X e.layer.idx=e.supply.length
  target : atLevel B.f B.Y e.layer.idx+e.pick.x=1+e.pick.stop
  emit : atLevel B.f B.emit e.layer.idx=e.pick.y
  use : atLevel B.f B.use e.layer.idx=e.pick.x

variable {B : Ledger} {e : Receipt} {es : List Receipt}

theorem Ledger.step (before : B.Reads i t) (idx : e.layer.idx=i+1) (loc : B.Local e)
    (g : Legal e.layer t e.pick) (dr : Drawn T s A t e) :
    B.Reads e.layer.idx (out e.layer t e.pick) := by
  obtain ⟨a,b⟩ := before
  obtain ⟨sc,dt,em,us⟩ := loc
  have len := dr.size
  have bal := g.balance.1
  have eq : (out e.layer t e.pick).b=t.b+(own e.layer t e.pick : Int)+e.pick.m-1-e.pick.stop+e.pick.x := rfl
  rw [idx] at sc dt em us ⊢
  unfold Ledger.init at a
  unfold Ledger.rel at b
  constructor
  · rw [Ledger.init,balance_step]
    omega
  · rw [Ledger.rel,balance_step]
    omega
#print axioms Ledger.step

theorem Ledger.cut_eq (rd : B.Reads i t) :
    cut t=(B.init i).natAbs+(B.rel i).natAbs := by
  obtain ⟨a,b⟩ := rd
  unfold cut
  omega
#print axioms Ledger.cut_eq

def fees (es : List Receipt) := (es.map fun e => localFee e.layer e.pick).sum
def totals (f : Nat → Int) (i n : Nat) :=
  ((List.range' (i+1) n).map fun j => (f j).natAbs).sum

theorem Replay.account (h : Replay T s A t rs es n)
    (order : rs.map Layer.idx=List.range' (i+1) m)
    (before : B.Reads i t) (align : ∀ e∈es, B.Local e) :
    B.init (i+m)=0 ∧ B.rel (i+m)=0 ∧
      n=fees es+totals B.init i m+totals B.rel i m := by
  induction h generalizing i m with
  | nil d =>
    have len := congrArg List.length order
    simp only [List.length_map,List.length_nil,List.length_range'] at len
    have a := before.initial
    have b := before.releases
    obtain ⟨ha,hl,hb,_⟩ := d
    rw [← len,Nat.add_zero]
    exact ⟨by omega,by omega,rfl⟩
  | @cons t e rs es n leg dr _ ih =>
    cases m with
    | zero => simp at order
    | succ m =>
      rw [List.map_cons,List.range'_succ,List.cons.injEq] at order
      have next := Ledger.step before order.1 (align _ (.head _)) leg dr
      have price := Ledger.cut_eq next
      rw [order.1] at next price
      obtain ⟨a,b,c⟩ := ih order.2 next (fun e h => align _ (.tail _ h))
      rw [show i+m.succ=i+1+m by omega]
      refine ⟨a,b,?_⟩
      simp only [fees,totals,List.range'_succ,List.map_cons,List.sum_cons] at c ⊢
      omega
#print axioms Replay.account

end Scan
end P2775Temporal
