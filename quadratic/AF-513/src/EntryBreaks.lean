import PaymentValue
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

open Pay
def cppParking (v : Bins) (d base : Nat) (r z : Pay) : Int :=
  (base:Int)+2*((if r=NONE then 0 else 1)+(if z=NONE then 0 else 1))+
    v.prefixSum (payCounts r z)+payU d r+payS d z

def parkAmount (v : Bins) (h base : Nat) (r z : Pay) :=
  base+2*(payLayers h r z).length+
    (v.prefixSum (payCounts r z)+extras h r z-P2775Temporal.discount r z)

theorem park_amount (b : Bins) (d base : Nat) (r z : Pay)
    (ok : P2775Temporal.discount r z≤b.prefixSum (payCounts r z)+extras (d+1) r z) :
    cppParking b d base r z=parkAmount b (d+1) base r z := by
  have off := pay_offset d r z
  unfold cppParking parkAmount payLayers Pay.on
  rw [List.length_append]
  by_cases a : r=NONE <;> by_cases c : z=NONE <;>
    simp only [if_true,if_false,a,c,List.length_cons,List.length_nil] at * <;> omega
#print axioms park_amount

theorem cpp_price {d m g base l : Nat} {need : Bool} {r z : Pay}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (f : ArithmeticFork T s A need y (d+1) m g base) (ok : allowed T y (d+1) r z)
    (fit : admissible (forkDepths T A y s (d+1) m g) (d+1) r z a l) :
    let b := forkDepths T A y s (d+1) m g
    let P := cppPrefix (cppRow b d r z true)
    let L := cppPrefix (cppRow b d r z false)
    cppParking b d base r z+(P[a]?.getD 0:Int)+(L[l]?.getD 0:Int)+a+l+payFront r z=
      (entryPrice b (d+1) base r z a l:Int) := by
  intro b P L
  have nz : z≠NONE → 0<d := fun h => by have := (ok.2.1 h).1; omega
  have ea := read_prefix (row_perm b d r z true nz) fit.2.1
  have el := read_prefix (row_perm b d r z false nz) fit.2.2
  unfold P L
  rw [ea,el,park_amount b d base r z (pay_nonnegative vs ns va ha f ok fit.1)]
  unfold entryPrice numericFee parkAmount
  omega
#print axioms cpp_price

theorem entry_prefix {b : Bins} {h base k l i j : Nat} {r z : Pay} (a : i≤k) (c : j≤l) :
    base≤parkAmount b h base r z ∧
    parkAmount b h base r z+bill (priceRow b h r z true) i+i+payFront r z≤
      entryPrice b h base r z k l ∧
    entryPrice b h base r z k j≤entryPrice b h base r z k l := by
  have := shorter_take id (nearest id (priceRow b h r z true)) a
  have := shorter_take id (nearest id (priceRow b h r z false)) c
  unfold parkAmount entryPrice numericFee bill
  omega
#print axioms entry_prefix
end Scan
end P2775Temporal
