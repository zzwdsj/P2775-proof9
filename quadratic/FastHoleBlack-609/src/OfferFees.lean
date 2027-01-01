import BaseFees
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

theorem offer_size {A : Holes} {t : EntryState} {p : Nat}
    (off : ArithmeticOffer T s A t p) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (width : t.a+t.l<T.vertices.length) :
    p≤30*(T.vertices.length*T.vertices.length) := by
  obtain ⟨d,y,h,H,v,P,c,r,e,pk,low,cap,neg,⟨q,W,i,m,na,nl,nc,price⟩,bill⟩ :=
    off.real vs ns va ha
  obtain ⟨ax,vh,span⟩ := e.axis vs ns va ha
  have ht := Nat.le_trans ax.bound (depth_size ax.vy)
  have := initial_size e ht
  have small := m.cap ax pk low span
  have size := m.size ax pk
  have corelen : (core T y h q).length=h := by simp [core,home,mainRange]
  have aux {R : List Wire} {a l : List Supply} {j : List Nat}
      (eq : rearPrice T s R a l j=r)
      (room : R.length+a.length+l.length+j.length≤4*T.vertices.length) :
      r≤4*(T.vertices.length*T.vertices.length) := by
    rw [← eq,← Nat.mul_assoc]
    exact Nat.le_trans (rear_price_size _ _) (Nat.mul_le_mul_right _ room)
  have bound := aux price (by rw [List.length_append,corelen,na,nl,nc]; omega)
  have pos : 1≤T.vertices.length := by omega
  have := Nat.mul_le_mul_left T.vertices.length pos
  rw [Nat.mul_one] at this
  omega
#print axioms offer_size
end Scan
end P2775Temporal
