import FrontOwn
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s v z x j a l c p : Nat} {A B : Holes} {Q : List ParkEntry}

theorem shorter_take (f : Nat → Nat) (xs : List Nat) (h : a≤l) :
    weight f (xs.take a) ≤ weight f (xs.take l) := by
  induction xs generalizing a l with
  | nil => simp [weight]
  | cons x xs ih =>
    cases a with
    | zero => simp [weight]
    | succ a =>
      cases l with
      | zero => omega
      | succ l =>
        have e := ih (a:=a) (l:=l) (by omega)
        simp only [weight,List.take_succ_cons,List.map_cons,List.sum_cons] at *
        omega
#print axioms shorter_take
theorem ArithmeticOffer.refund {t : EntryState} (g : ArithmeticOffer T s A t p)
    (ha : a≤t.a) (hl : l≤t.l) :
    ∃ q, ArithmeticOffer T s A ⟨a,l,t.b,t.need⟩ q ∧ q+t.a+t.l≤p+a+l := by
  rcases g with ⟨hn,eq,hb,cap,rfl⟩|⟨y,h,m,b,d,r,z,f,o,e,⟨fit,ca,cl⟩,rfl⟩
  · refine ⟨lockedPrice T s A l,.inl ⟨hn,by dsimp; omega,hb,by dsimp; omega,rfl⟩,?_⟩
    have := shorter_take (T.cutTree.distance s)
      (nearest (T.cutTree.distance s) (rearPoints T s A)) hl
    unfold lockedPrice
    omega
  · let V := forkDepths T A y s h m b
    refine ⟨entryPrice V h d r z a l,.inr ⟨y,h,m,b,d,r,z,f,o,e,
      ⟨fit,Nat.le_trans ha ca,Nat.le_trans hl cl⟩,rfl⟩,?_⟩
    have ah : bill (priceRow V h r z true) a ≤ bill (priceRow V h r z true) t.a :=
      shorter_take _ _ ha
    have lh : bill (priceRow V h r z false) l ≤ bill (priceRow V h r z false) t.l :=
      shorter_take _ _ hl
    unfold entryPrice numericFee
    dsimp [V] at *
    omega
#print axioms ArithmeticOffer.refund
end P2775Temporal
