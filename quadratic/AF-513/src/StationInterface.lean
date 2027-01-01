import StationBuild
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

def StationCost (T : RootedTree) (y s h : Nat) (P : List ParkEntry) (A : Holes)
    (a l c p : Nat) :=
  ∃ q W i,
    let R := core T y h q ++ W
    let u := pickStock T y s h P A R true a
    let t := pickStock T y s h P A R false l
    StationModes T y h P A q W i ∧ u.length=a ∧ t.length=l ∧ i.length=c ∧
      rearPrice T s R u t i=p

theorem station_cost_iff {l c n} (ax : Axis T y s h) (va : ValidHoles T.cutTree A)
    (span : h=0 ∨ RearSpan T y s h A) (pk : Good T y P) (low : ∀ e∈P, e.1≤h) :
    CenterCost T y s h P A a l c n ↔ StationCost T y s h P A a l c n := by
  constructor
  · rintro ⟨L,i,cent,g,na,nl,nc,price⟩
    obtain ⟨q,W,perm,sup⟩ := cent.split_core ax pk
    have m := StationModes.extract ax span pk low sup (g.permute perm)
    simp only [rearPrice,pick_perm T y s h P A perm,travel_perm T perm] at na nl price
    exact ⟨q,W,i,m,na,nl,nc,price⟩
  · rintro ⟨q,W,i,m,na,nl,nc,price⟩
    exact ⟨_,i,m.support.centered ax,m.build ax pk va span low a l,na,nl,nc,price⟩

def StationOffer (T : RootedTree) (s : Nat) (A : Holes) (t : EntryState) (price : Nat) :=
  ∃ d y h H p P, ∃ c r : Nat, CountEntry T s A t.need d y h H p ∧
    Good T y P ∧ (∀ e∈P, e.1≤h) ∧ c≤2 ∧ t.b= - (c : Int) ∧
    StationCost T y s h P H t.a t.l c r ∧
    price=p+d.length+h+2*P.length+r+(t.a+t.l+c)

def StationBudget (T : RootedTree) (w : World) (limit : Nat) :=
  ∃ t p f, StationOffer T w.robot w.holes t p ∧ SharedFront T w.robot w.holes t f ∧
    p+f+T.dep w.robot≤limit

theorem station_offer_iff (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (t : EntryState) (n : Nat) :
    CountOffer T s A t n ↔ StationOffer T s A t n := by
  constructor
  · rintro ⟨d,y,h,H,p,P,c,r,e,pk,lo,cap,neg,g,price⟩
    obtain ⟨ax,vh,span⟩ := e.axis vs ns va ha
    exact ⟨d,y,h,H,p,P,c,r,e,pk,lo,cap,neg,(station_cost_iff ax vh span pk lo).mp g,price⟩
  · rintro ⟨d,y,h,H,p,P,c,r,e,pk,lo,cap,neg,g,price⟩
    obtain ⟨ax,vh,span⟩ := e.axis vs ns va ha
    exact ⟨d,y,h,H,p,P,c,r,e,pk,lo,cap,neg,(station_cost_iff ax vh span pk lo).mpr g,price⟩

variable {W : World}
theorem station_budget_iff (vs : T.valid W.robot)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    SolvesWithin T W n ↔ W.robot=T.root ∨ (W.robot≠T.root ∧ StationBudget T W n) := by
  rw [count_budget_iff vs va ha]
  apply or_congr_right
  apply and_congr_right
  intro ns
  simp only [CountBudget,StationBudget,station_offer_iff vs ns va ha]

theorem prefix_station_iff (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    PrefixBudget T W n ↔ StationBudget T W n := by
  rw [prefix_count_iff vs ns va ha]
  simp only [CountBudget,StationBudget,station_offer_iff vs ns va ha]

#print axioms station_cost_iff
#print axioms station_offer_iff
#print axioms station_budget_iff
#print axioms prefix_station_iff

end P2775Temporal
