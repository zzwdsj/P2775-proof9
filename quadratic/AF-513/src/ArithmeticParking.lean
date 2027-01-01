import SlotExtract
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

def parkingFee (T : RootedTree) (y s h : Nat) (o : Bins) (p q : Pay) :=
  (o.first (payCounts p q)).fee T y s + extras h p q - discount p q

def ParkingCost (T : RootedTree) (y s h : Nat) (o : Bins) (p q : Pay) (a l n : Nat) :=
  LegalPay T y h p q ∧ o.fits (payCounts p q) ∧
    ArrayCost T y s h (payLayers h p q) (o.after (payCounts p q)) a l
      (parkingFee T y s h o p q) n

theorem Slots.reprice (a : Slots T y h o r z) (inv : Inventory T y s h A o)
    (sp : RearSpan T y s h A) (ns : s≠T.root)
    (draw : Draw o (spent r z) t) {k l : Nat}
    (arr : ArrayCost T y s h (payLayers h r.kind z.kind) t k l
      (internalFee T y s h r.relay (wires T y r z) (loans r z)) n) :
    ∃ n'≤n, ParkingCost T y s h o r.kind z.kind k l n' := by
  obtain ⟨ra,rl,eq⟩ := arr
  have cmp := inv.reduce draw _ k l ra rl
  dsimp only at cmp
  rw [(slot_counts r z).1] at cmp
  obtain ⟨fit,ea,el,le⟩ := cmp
  have quote := (a.quote inv sp ns).1
  have first : discount r.kind z.kind ≤ (o.first (payCounts r.kind z.kind)).fee T y s +
      extras h r.kind z.kind := by
    obtain ⟨r',z',e,f,b,u,v,spent'⟩ := a.legal.assign inv fit
    have ex := (b.quote inv sp ns).2 u v
    rw [spent',e,f] at ex
    omega
  refine ⟨_,?_,a.legal,fit,ea,el,rfl⟩
  unfold parkingFee
  omega

theorem StationCost.arithmetic {l j : Nat} (price : StationCost T y s h P A k l j n)
    (inv : Inventory T y s h A o) (sp : RearSpan T y s h A) (ns : s≠T.root)
    (pk : Good T y P) (low : ∀ e∈P, e.1≤h) (va : ValidHoles T.cutTree A) :
    ∃ p q n', ParkingCost T y s h o p q k l n' ∧ n'≤n ∧
      payFront p q=j ∧ payLayers h p q=layers P := by
  obtain ⟨q,W,c,m,na,nl,nc,price⟩ := price
  obtain ⟨r,z,eq,a,rel,pw,pc,draw⟩ := m.extract_slots inv sp ns pk low
  subst P q
  have perm := pw.append_left (core T y h r.relay)
  have fee : weight (T.cutTree.distance s) c=weight (T.cutTree.distance s) (loans r z) :=
    weight_perm pc _
  simp only [rearPrice,pick_perm T y s h _ A perm,travel_perm T perm,fee] at na nl price
  have arr := (a.priced inv sp ns va draw k l n).mp ⟨na,nl,price⟩
  obtain ⟨n',le,b⟩ := a.reprice inv sp ns draw arr
  exact ⟨_,_,n',b,le,by rw [← (slot_counts r z).2,← pc.length_eq,nc],(slot_layers _ _ _).symm⟩

theorem ParkingCost.real {p q : Pay} {l : Nat} (price : ParkingCost T y s h o p q k l n)
    (inv : Inventory T y s h A o) (sp : RearSpan T y s h A)
    (ns : s≠T.root) (va : ValidHoles T.cutTree A) :
    ∃ P, Good T y P ∧ (∀ e∈P, e.1≤h) ∧ layers P=payLayers h p q ∧
      StationCost T y s h P A k l (payFront p q) n := by
  obtain ⟨leg,fit,arr⟩ := price
  obtain ⟨r,z,er,ez,a,u,v,b⟩ := leg.assign inv fit
  subst p q
  have draw : Draw o (spent r z) (o.after (payCounts r.kind z.kind)) := by
    rw [b]; exact first_draw _ _
  have fee := (a.quote inv sp ns).2 u v
  rw [b] at fee
  have eq : parkingFee T y s h o r.kind z.kind =
      internalFee T y s h r.relay (wires T y r z) (loans r z) := by
    rw [parkingFee,fee,Nat.add_sub_cancel]
  rw [eq] at arr
  obtain ⟨la,ll,total⟩ := (a.priced inv sp ns va draw k l n).mpr arr
  obtain ⟨pk,low⟩ := a.good sp.positive
  exact ⟨_,pk,low,slot_layers _ _ _,_,_,_,a.build inv sp ns draw,la,ll,(slot_counts r z).2,total⟩

#print axioms Slots.reprice
#print axioms StationCost.arithmetic
#print axioms ParkingCost.real

end P2775Temporal
