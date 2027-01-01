import DirectArray
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

-- From here on G,S,Y store depths. The charges and capacities use only these numbers.
def depths (T : RootedTree) (y s : Nat) (o : Bins) : Bins :=
  let f := T.cutTree.distance (ascent T y 1)
  ⟨o.G.map f,o.S.map (T.cutTree.distance s),o.Y.map f⟩

def Bins.shifted (v : Bins) (h : Nat) : Bins :=
  ⟨v.G.map (· + (h-1)),v.S,v.Y.map (· + (h-1))⟩

def Bins.prefixSum (v : Bins) (k : Counts) :=
  (v.G.take k.cg).sum + (v.S.take k.cs).sum + (v.Y.take k.cy).sum

def priceRow (v : Bins) (h : Nat) (p q : Pay) (f : Bool) :=
  ((v.after (payCounts p q)).shifted h).row h (payLayers h p q) f

def numericFee (v : Bins) (h : Nat) (p q : Pay) (a l : Nat) :=
  v.prefixSum (payCounts p q) + extras h p q - discount p q +
  bill (priceRow v h p q true) a + bill (priceRow v h p q false) l

def admissible (v : Bins) (h : Nat) (p q : Pay) (a l : Nat) :=
  v.fits (payCounts p q) ∧ a≤(priceRow v h p q true).length ∧ l≤(priceRow v h p q false).length

theorem price_row_eq (T : RootedTree) (y s h : Nat) (o : Bins) (p q : Pay) (f : Bool) :
    priceRow (depths T y s o) h p q f =
      tariffs T y s h (o.after (payCounts p q)) (payLayers h p q) f := by
  simp [priceRow,depths,Bins.after,Bins.shifted,tariffs,Bins.prices,List.map_drop,Function.comp_def]

theorem numeric_iff {p q : Pay} {l : Nat} :
    ParkingCost T y s h o p q k l n ↔
      LegalPay T y h p q ∧ admissible (depths T y s o) h p q k l ∧
      n=numericFee (depths T y s o) h p q k l := by
  simp only [ParkingCost,ArrayCost,admissible,numericFee,price_row_eq,parkingFee]
  simp [Bins.fits,depths,Bins.prefixSum,Bins.fee,Bins.first,weight,List.map_take,and_assoc]

def forkDepths (T : RootedTree) (A : Holes) (y s h m g : Nat) :=
  depths T y s (forkBins T A y s h m g)

theorem fork_depths (ch : ChosenGroups T A H u y m g) (ax : Axis T y u 1) (s h : Nat) :
    let v := forkDepths T A y s h m g
    v.G=(groupChoice T A (siblings T u y) u g).holes.map (T.cutTree.distance u) ∧
    v.S=(otherPoints T A y s h).map (T.cutTree.distance s) ∧
    v.Y=1::(groupChoice T A (interior T u y) y (m-1)).holes.map (fun x => T.cutTree.distance y x+1) := by
  have e : (yChoice T A u y m).map (T.cutTree.distance u) =
      (yChoice T A u y m).map (fun x => T.cutTree.distance y x+1) := by
    apply List.map_congr_left
    intro x hx
    exact limb_true.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp ((ch.y_list ax).2.2 hx)).2).2
  simp only [forkDepths,depths,forkBins,ax.top,e]
  simp [yChoice,CutTree.distance,dist_diag]

#print axioms price_row_eq
#print axioms numeric_iff
#print axioms fork_depths

end P2775Temporal
