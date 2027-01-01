import SlotPrices
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

theorem Slots.quoteS (a : Slots T y h o r z) (inv : Inventory T y s h A o)
    (sp : RearSpan T y s h A) (ns : s≠T.root) :
    let e := z.base T y s + z.kind.extra h false
    let f := priceS T y s z + z.kind.hit S
    e≤f ∧ (z.localAt T y h S → e=f) := by
  have ax := sp.axis ns
  have step := a.srcS
  have pos := sp.positive
  cases z with
  | mk k x v =>
    cases k <;> simp [priceS,Slot.base,Slot.one,Slot.wires,Slot.loan,Pay.hit,Pay.extra,
      Slot.localAt,show travel T []=0 from rfl,weight] at ⊢
    · have lt := (a.legal.right (by simp)).1
      have e := ((inv.peer.mem _).mp (step.1 rfl)).2.other_price sp.start (a.right (by simp)) (by omega)
      simp only [travel,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,spanFee]
      dsimp only at e
      omega
    · have e := local_quote (x:=x) (a.right (by simp))
      rw [ax.top] at e ⊢
      exact e
    · have e := y_park_price sp.start ((inv.turn.mem _).mp (step.2.2 rfl)).2 (a.right (by simp))
      simp only [travel,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,spanFee]
      dsimp only at e
      omega
    · have e := ax.park_depth (Nat.le_refl h) (a.right (by simp))
      have a : 1=T.cutTree.distance s v := by simpa using e.symm
      exact ⟨Nat.le_of_eq a,a⟩

def internalFee (T : RootedTree) (y s h : Nat) (q : Option Nat) (R : List Wire) (c : List Nat) :=
  travel T (core T y h q ++ R) + weight (T.cutTree.distance s) c

theorem Slots.quote (a : Slots T y h o r z) (inv : Inventory T y s h A o)
    (sp : RearSpan T y s h A) (ns : s≠T.root) :
    let e := (spent r z).fee T y s + extras h r.kind z.kind
    let f := internalFee T y s h r.relay (wires T y r z) (loans r z) + discount r.kind z.kind
    e≤f ∧ (r.localAt T y 1 G → z.localAt T y h S → e=f) := by
  obtain ⟨p,u⟩ := a.quoteU inv sp ns
  obtain ⟨l,v⟩ := a.quoteS inv sp ns
  simp only [internalFee,loans,wires,base_sum,extras,discount,travel_append,weight_append,priceU,priceS]
    at p u l v ⊢
  exact ⟨by omega,fun i j => by have := u i; have := v j; omega⟩

#print axioms Slots.quoteS
#print axioms Slots.quote

end P2775Temporal
