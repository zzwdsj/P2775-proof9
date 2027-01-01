import ReadyLocked
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

open Pay
def payU (d : Nat) : Pay → Int
  | G => -1 | S | F => d+1 | Y => 3 | NONE => 0
def payS (d : Nat) : Pay → Int
  | S => -1 | G | Y => d+1 | F => 1 | NONE => 0

theorem pay_offset (d : Nat) (r z : Pay) :
    payU d r+payS d z=(extras (d+1) r z:Int)-P2775Temporal.discount r z := by
  cases r <;> cases z <;> simp [payU,payS,extras,P2775Temporal.discount,Pay.extra,Pay.hit] <;> omega
#print axioms pay_offset

theorem pay_nonnegative {h m g base : Nat} {need : Bool} {r z : Pay}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (f : ArithmeticFork T s A need y h m g base) (ok : allowed T y h r z)
    (fit : (forkDepths T A y s h m g).fits (payCounts r z)) :
    P2775Temporal.discount r z≤(forkDepths T A y s h m g).prefixSum (payCounts r z)+extras h r z := by
  obtain ⟨_,_,_,e,pos,_,ch⟩ := f.entry vs ns
  obtain ⟨ax,_,span⟩ := e.axis vs ns va ha
  have inv := e.indexed vs ns va ha pos ch
  have fit' : (forkBins T A y s h m g).fits (payCounts r z) := by
    simpa [forkDepths,depths,Bins.fits] using fit
  obtain ⟨p,q,b,c,d,i,j,k⟩ := ((allowed_iff ax pos).mp ok).assign inv fit'
  have eq := (d.quote inv (span.resolve_left (Nat.ne_of_gt pos)) ns).2 i j
  rw [k,b,c] at eq
  have le := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq eq.symm)
  simpa [forkDepths,depths,Bins.prefixSum,Bins.first,Bins.fee,weight,List.map_take] using le
#print axioms pay_nonnegative

def cppPrefix (l : List Nat) := running (ordered l) 0

theorem read_prefix {l t : List Nat} {k : Nat} (p : l.Perm t) (cap : k≤l.length) :
    (cppPrefix t)[k]?.getD 0=bill l k := by
  rw [cppPrefix,← ordered_perm p,(running_spec _ _).2 k (by
    rw [ordered,(nearest_perm _ _).length_eq]; exact cap)]
  simp [bill,weight,ordered]
#print axioms read_prefix
end Scan
end P2775Temporal
