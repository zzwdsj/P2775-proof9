import ArithmeticOffer
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

variable {t : EntryState} {W : World}

theorem StationOffer.arithmetic (offer : StationOffer T s A t n)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true) :
    ∃ k≤n, ArithmeticOffer T s A t k := by
  obtain ⟨d,y,h,H,p,P,c,r,e,pk,low,_,neg,rc,price⟩ := offer
  by_cases zero : h=0
  · have nil : P=[] := List.eq_nil_iff_forall_not_mem.mpr fun v m => by
      have := (pk.1 _ m).1
      have := low _ m
      omega
    subst P h
    have facts : t.need=false ∧ d=[] ∧ y=s ∧ H=A ∧ p=0 := by
      generalize hn : t.need=b at e ⊢
      cases e
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨need,rfl,rfl,rfl,rfl⟩ := facts
    obtain ⟨a,rfl,cap,fee⟩ := (direct_station vs ns va).mp rc
    refine ⟨n,Nat.le_refl _,.inl ⟨need,a,by simpa using neg,cap,?_⟩⟩
    simpa [a,fee] using price
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨m,g,f,ch⟩ := e.fork vs ns pos
  obtain ⟨ax,vh,span⟩ := e.axis vs ns va ha
  have inv := e.indexed vs ns va ha pos ch
  obtain ⟨u,v,k,cost,le,front,ly⟩ := rc.arithmetic inv (span.resolve_left zero) ns pk low vh
  obtain ⟨leg,ok,eq⟩ := numeric_iff.mp cost
  refine ⟨_,?_,.inr ⟨y,h,m,g,_,u,v,f,(allowed_iff ax pos).mpr leg,
    by rwa [front],ok,rfl⟩⟩
  rw [entryPrice,ly,layers,List.length_map,front,forkDepths,← eq]
  omega

theorem arithmetic_offer_iff (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (t : EntryState) (n : Nat) :
    (∃ k≤n, StationOffer T s A t k) ↔ (∃ k≤n, ArithmeticOffer T s A t k) := by
  constructor
  · rintro ⟨k,le,a⟩
    obtain ⟨j,b,c⟩ := a.arithmetic vs ns va ha
    exact ⟨j,Nat.le_trans b le,c⟩
  · rintro ⟨k,b,c⟩
    exact ⟨k,b,c.real vs ns va ha⟩

def ArithmeticBudget (T : RootedTree) (W : World) (n : Nat) :=
  ∃ t p f, ArithmeticOffer T W.robot W.holes t p ∧ SharedFront T W.robot W.holes t f ∧
    p+f+T.dep W.robot≤n

theorem station_arithmetic_iff (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    StationBudget T W n ↔ ArithmeticBudget T W n := by
  constructor
  · rintro ⟨t,p,f,a,b,le⟩
    obtain ⟨k,lt,g⟩ := a.arithmetic vs ns va ha
    exact ⟨t,k,f,g,b,by omega⟩
  · rintro ⟨t,p,f,a,b,le⟩
    exact ⟨t,p,f,a.real vs ns va ha,b,le⟩

theorem prefix_arithmetic_iff (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    PrefixBudget T W n ↔ ArithmeticBudget T W n :=
  (prefix_station_iff vs ns va ha n).trans (station_arithmetic_iff vs ns va ha n)

theorem arithmetic_budget_iff (vs : T.valid W.robot)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true) (n : Nat) :
    SolvesWithin T W n ↔ W.robot=T.root ∨ (W.robot≠T.root ∧ ArithmeticBudget T W n) := by
  rw [station_budget_iff vs va ha]
  exact or_congr_right (and_congr_right fun ns => station_arithmetic_iff vs ns va ha n)

#print axioms StationOffer.arithmetic
#print axioms arithmetic_offer_iff
#print axioms station_arithmetic_iff
#print axioms prefix_arithmetic_iff
#print axioms arithmetic_budget_iff

end P2775Temporal
