import PaymentGuard
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {s y d m g base : Nat} {A : Holes} {need : Bool}

local instance (p q d : Nat) (r z : Pay) : Decidable (cppAllowed p q d r z) := by
  unfold cppAllowed; infer_instance
local instance (v : Bins) (k : P2775Temporal.Counts) : Decidable (v.fits k) := by
  unfold Bins.fits; infer_instance

def Adj.paymentsFor (G : Adj T) (s : Nat) (A : Holes) (B : Nat) (f : ForkInput) : Calls :=
  let d := f.h-1
  let b := G.vectors A (ascent T f.y 1) f.y
  let adj := b.adjust f.m f.g
  let v := Bins.mk adj.2.1 (G.otherDepths A s f.y d) adj.2.2
  payments.flatMap fun r => payments.flatMap fun z =>
    if cppAllowed b.sizeG (G.otherSize A s f.y d) d r z ∧ v.fits (payCounts r z) then
      (paymentGrid v d f.base r z f.need).loop (initWidth T s A) B (rows T s A)
    else []

theorem Adj.payments_pos (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (B : Nat)
    (f : ArithmeticFork T s A need y (d+1) m g base) :
    let x := ForkInput.mk need y (d+1) m g base
    G.paymentsFor s A B x=(payCalls T s A x).filter
      (checkOffer (initWidth T s A) B (rows T s A) false) := by
  obtain ⟨_,_,_,e,_,_,ch⟩ := f.entry vs ns
  have ax := (e.axis vs ns va ha).1
  have v := (G.actual_bins ax ch).2
  simp only [Adj.paymentsFor,payCalls,Nat.add_sub_cancel,v,flat_filter]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r _
  apply congrArg List.flatten
  apply List.map_congr_left
  intro z _
  have eq := G.allowed_spec A ax r z
  split
  · rename_i good
    have ok := eq.mp good.1
    have nz : z≠Pay.NONE → 0<d := fun a => (good.1.2.1 a).1
    rw [dif_pos ⟨ok,good.2⟩,Grid.loop_eq,grid_items _ _ _ _ _ _ nz
      (pay_nonnegative vs ns va ha f ok good.2)]
  · rename_i bad
    rw [dif_neg (fun a => bad ⟨eq.mpr a.1,a.2⟩)]
    rfl
#print axioms Adj.payments_pos

theorem Adj.payments_spec (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (B : Nat) (x : ForkInput)
    (f : ArithmeticFork T s A x.need x.y x.h x.m x.g x.base) :
    G.paymentsFor s A B x=(payCalls T s A x).filter
      (checkOffer (initWidth T s A) B (rows T s A) false) := by
  rcases x with ⟨b,y,h,m,g,p⟩
  cases h with
  | zero =>
    obtain ⟨_,_,_,_,pos,_⟩ := f.entry vs ns
    exact False.elim (Nat.lt_irrefl 0 pos)
  | succ d => exact G.payments_pos vs ns va ha B f
#print axioms Adj.payments_spec

theorem pay_over {x : ForkInput} {B M : Nat} {rs : List Layer} (h : B<x.base) :
    (payCalls T s A x).filter (checkOffer M B rs false)=[] := by
  apply List.filter_eq_nil_iff.mpr
  rintro ⟨t,c⟩ m ok
  obtain ⟨_,_,_,_,_,_,rfl⟩ := (pay_calls _ _ _ _ _ _).mp m
  simp only [checkOffer,entryPrice,Bool.and_eq_true,decide_eq_true_eq] at ok
  omega
#print axioms pay_over
end Scan
end P2775Temporal
