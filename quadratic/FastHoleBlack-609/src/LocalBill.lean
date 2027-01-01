import LedgerRows
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {es : List Receipt} {e : Receipt} {P : List Pulse} {Y : List Nat}

def parks (es : List Receipt) := (es.map fun e => e.pick.stop).sum
def tips (es : List Receipt) := (es.map fun e => if e.pick.y=2 then 1 else 0).sum
def saved (es : List Receipt) := (es.map fun e =>
  if e.pick.stop=1 ∧ 0<e.pick.m ∧ e.pick.x<1+e.pick.stop then 1 else 0).sum

theorem receipt_bill (es : List Receipt) :
    fees es+2*saved es=(es.map fun e => raw e.layer e.pick).sum + 3*parks es+tips es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [fees,parks,saved,tips,List.map_cons,List.sum_cons] at ih ⊢
    have eq : localFee e.layer e.pick +
        2*(if e.pick.stop=1 ∧ 0<e.pick.m ∧ e.pick.x<1+e.pick.stop then 1 else 0) =
        raw e.layer e.pick + 3*e.pick.stop + (if e.pick.y=2 then 1 else 0) := by
      unfold localFee raw
      by_cases b : e.pick.stop=1 ∧ 0<e.pick.m ∧ e.pick.x<1+e.pick.stop
      · rw [if_pos b,if_pos b]
        have := b.1
        omega
      · rw [if_neg b,if_neg b]
        omega
    omega
#print axioms receipt_bill

theorem Replay.expense (g : Replay T s A t (rows T s A) es n)
    (vs : T.valid s) (ns : s≠T.root) (neg : t.b≤0) (h : Schedule T s Q P Y)
    (link : es.map receiptKey=P.map pulseKey)
    (task : ∀ e∈es, atLevel (level T s) Y e.layer.idx + e.pick.x=1+e.pick.stop)
    (stops : parks es=Q.length)
    (demand : weight (radial T s) Y + weight (radial T s) (P.flatMap Pulse.use)=Q.length)
    (emit : weight (radial T s) (P.flatMap Pulse.emit)=tips es) :
    let X := es.flatMap Receipt.supply
    let d := charge T s (es.flatMap Receipt.give)
    d+2*Q.length+estimate T s X (List.replicate t.b.natAbs (T.par s)++Y)+
      releaseBill T s P t.a t.l=n+2*saved es := by
  obtain ⟨_,_,_,price⟩ := g.scheduled vs ns neg h link task
  have bill := receipt_bill es
  have sum := g.once.2
  dsimp only
  rw [releaseBill,estimate,estimate,zero_anchor vs ns,zero_anchor vs ns]
  omega
#print axioms Replay.expense

theorem Replay.restore (g : Replay T s A t (rows T s A) es n)
    (vs : T.valid s) (ns : s≠T.root) (off : ArithmeticOffer T s A t d)
    (h : Schedule T s Q P Y) (link : es.map receiptKey=P.map pulseKey)
    (task : ∀ e∈es, atLevel (level T s) Y e.layer.idx + e.pick.x=1+e.pick.stop)
    (stops : parks es=Q.length)
    (demand : weight (radial T s) Y + weight (radial T s) (P.flatMap Pulse.use)=Q.length)
    (emit : weight (radial T s) (P.flatMap Pulse.emit)=tips es)
    {D : PairList Nat} {X Z : List Nat}
    (supply : (es.flatMap Receipt.supply).Perm (src D++X))
    (targets : (dst D++Z).Perm (List.replicate t.b.natAbs (T.par s)++Y))
    (amount : D.length=saved es)
    (agree : ∀ e∈D, level T s e.1=level T s e.2)
    (direct : ∀ e∈D, T.cutTree.distance e.1 e.2+2=radial T s e.1+radial T s e.2) :
    ∃ f, SharedFront T s A t f ∧ f≤n := by
  obtain ⟨neg,blocked⟩ := offer_debit off
  obtain ⟨E,debit,nd,stock⟩ := g.debit blocked
  obtain ⟨counts,len,_⟩ := g.scheduled vs ns neg h link task
  have size : X.length=Z.length := by
    have a := supply.length_eq
    have b := targets.length_eq
    simp only [src,dst,List.length_append,List.length_replicate,List.length_map] at a b
    omega
  obtain ⟨F,u,k,b,p,lu,lk,lb,_,bill⟩ := h.build vs ns counts (supply.nodup_iff.mp nd)
    (fun x m => stock x (supply.mem_iff.mpr m)) targets size agree direct
  have amt := g.expense vs ns neg h link task stops demand emit
  dsimp only at amt
  rw [estimate_perm T s supply (.refl _)] at amt
  refine ⟨_,⟨E,_,Q,_,debit,h.good,neg,⟨F,u,k,b,p,lu,lk,lb,rfl⟩,rfl⟩,?_⟩
  omega
#print axioms Replay.restore

end Scan
end P2775Temporal
