import EntryWidth
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {r : Layer} {p : Pick} {t u : EntryState} {rs cs : List Layer}
variable {a b i j k m n d y z : Nat}

variable {T : RootedTree} {s B : Nat} {A : Holes} {W : World}

def entriesFor (T : RootedTree) (s : Nat) (A : Holes) (B : Nat)
    (skip : EntryState → Nat → Prop) : Prices := fun t p =>
  let rs := rows T s A
  let M := min ((rearPoints T s A).length+2) (rs.map targets).sum+1
  ArithmeticOffer T s A t p ∧ t.a+t.l<M ∧ max (left t) t.need.toNat≤(rs.map holes).sum ∧
  Under B p ∧ (skip t p ∨ Under B (p+lower rs t-cut t))

def cheapest (I : Prices) : Prices := fun t p => I t p ∧ ∀ c, I t c → p≤c

theorem min_price {P : Nat → Prop} (h : P n) : ∃ m, P m ∧ ∀ c, P c → m≤c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : ∃ m, m<n ∧ P m
    · obtain ⟨m,lt,p⟩ := low
      exact ih m lt p
    · exact ⟨n,h,fun c p => Nat.le_of_not_lt fun lt => low ⟨c,lt,p⟩⟩
#print axioms min_price

theorem cheapest_iff (I : Prices) : Can (cheapest I) rs n ↔ Can I rs n := by
  constructor
  · rintro ⟨t,c,m,⟨h,_⟩,q,le⟩
    exact ⟨_,_,_,h,q,le⟩
  rintro ⟨t,c,m,h,q,le⟩
  obtain ⟨d,p,low⟩ := min_price h
  exact ⟨_,_,_,⟨p,low⟩,q,by have := low _ h; omega⟩
#print axioms cheapest_iff

theorem rows_order (T : RootedTree) (s : Nat) (A : Holes) :
    Consecutive 1 (rows T s A) := by
  rw [Consecutive,row_indices]
  simp [rows]
#print axioms rows_order

theorem entries_iff (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (skip : EntryState → Nat → Prop)
    (lim : Under B n) :
    Can (cheapest (entriesFor T s A B skip)) (rows T s A) n ↔
    Can (ArithmeticOffer T s A) (rows T s A) n := by
  rw [cheapest_iff]
  constructor
  · rintro ⟨t,c,m,⟨h,_⟩,q,le⟩
    exact ⟨_,_,_,h,q,le⟩
  rintro ⟨t,c,m,h,q,le⟩
  have width := offer_width h vs ns va ha
  obtain ⟨tasks,holes⟩ := q.entry_room (rows_order _ _ _)
  unfold right at tasks
  have fee := q.lower_bound
  unfold Under at lim
  exact ⟨t,c,m,⟨h,by omega,holes,by unfold Under;omega,.inr (by unfold Under;omega)⟩,q,le⟩
#print axioms entries_iff

theorem entries_solves (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (skip : EntryState → Nat → Prop) (lim : Under B n) :
    Can (cheapest (entriesFor T W.robot W.holes B skip)) (rows T W.robot W.holes) n ↔
      SolvesWithin T W (n+T.dep W.robot) := by
  rw [entries_iff vs ns va ha skip lim,solves_iff_scan vs ns va ha]
  simp [Can,ScanBudget]
#print axioms entries_solves

theorem entry_break (A L : List Nat) (c a l z : Nat) (b : Int) (h : Bool)
    (le : z≤l) (ok : Under B (c+(A.take a).sum+(L.take l).sum+
      lower rs ⟨a,l,b,h⟩)) :
    Under B (c+(A.take a).sum+(L.take z).sum+lower rs ⟨a,z,b,h⟩) := by
  have cheap := shorter_take id L le
  simp [weight] at cheap
  have lb' := lb_mono targets rs (show a+z+b.toNat≤a+l+b.toNat by omega)
  simp only [Under,lower,right,left] at *
  omega
#print axioms entry_break

end Scan
end P2775Temporal
