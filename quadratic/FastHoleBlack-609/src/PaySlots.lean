import JointPrefix
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

inductive Pay where
  | G | S | Y | F | NONE
  deriving DecidableEq

open Pay

def Pay.hit (r k : Pay) := if r=k then 1 else 0
def Pay.on (r : Pay) (i : Nat) := if r=NONE then [] else [i]
def payCounts (r z : Pay) : Counts :=
  ⟨r.hit G + z.hit G,r.hit S + z.hit S,r.hit Y + z.hit Y⟩
def payFront (r z : Pay) := r.hit F + z.hit F
def payLayers (h : Nat) (r z : Pay) := r.on 1 ++ z.on h

def Pay.extra (r : Pay) (h : Nat) (first : Bool) : Nat :=
  match r with
  | G => if first then 0 else h
  | S => if first then h else 0
  | F => if first then h else 1
  | Y => if first then 3 else h
  | NONE => 0
def discount (r z : Pay) := r.hit G + z.hit S
def extras (h : Nat) (r z : Pay) := r.extra h true + z.extra h false

def BranchAt (T : RootedTree) (y i : Nat) :=
  ∃ v, Parking T.cutTree (ascent T y) (T.dep y) i v

structure LegalPay (T : RootedTree) (y h : Nat) (r z : Pay) : Prop where
  left : r≠NONE → BranchAt T y 1
  right : z≠NONE → 1<h ∧ BranchAt T y h
  relay : r=Y → 1<h
  direct : z=Y → r≠NONE

structure Slot where
  kind : Pay
  src : Nat
  dst : Nat

def Slot.stops (b : Slot) (i : Nat) := (b.kind.on i).map (fun j => (j,b.dst))
def Slot.one (b : Slot) (k : Pay) := if b.kind=k then [b.src] else []
def Slot.loan (b : Slot) := if b.kind=F then [b.dst] else []
def Slot.relay (b : Slot) : Option Nat := if b.kind=Y then some b.src else none
def Slot.wires (b : Slot) (T : RootedTree) (y : Nat) (first : Bool) : List Wire :=
  match b.kind with
  | G | S => [((false,b.src),b.dst)]
  | F | NONE => []
  | Y => if first then [((false,ascent T y 2),b.dst)] else [((true,b.src),b.dst)]

def Slot.has (b : Slot) (o : Bins) :=
  (b.kind=G → b.src∈o.G) ∧ (b.kind=S → b.src∈o.S) ∧ (b.kind=Y → b.src∈o.Y)
def Slot.park (b : Slot) (T : RootedTree) (y i : Nat) :=
  b.kind≠NONE → Parking T.cutTree (ascent T y) (T.dep y) i b.dst

def spent (r z : Slot) : Bins := ⟨r.one G ++ z.one G,r.one S ++ z.one S,r.one Y ++ z.one Y⟩
def stops (h : Nat) (r z : Slot) := r.stops 1 ++ z.stops h
def wires (T : RootedTree) (y : Nat) (r z : Slot) := r.wires T y true ++ z.wires T y false
def loans (r z : Slot) := r.loan ++ z.loan

variable {r z : Slot} {o : Bins}

structure Slots (T : RootedTree) (y h : Nat) (o : Bins) (r z : Slot) : Prop where
  legal : LegalPay T y h r.kind z.kind
  left : r.park T y 1
  right : z.park T y h
  srcU : r.has o
  srcS : z.has o

theorem slot_layers (h : Nat) (r z : Slot) : layers (stops h r z)=payLayers h r.kind z.kind := by
  simp [layers,stops,Slot.stops,payLayers,List.map_map,Function.comp_def]

theorem slot_counts (r z : Slot) : (spent r z).counts=payCounts r.kind z.kind ∧
    (loans r z).length=payFront r.kind z.kind := by
  have len (b : Slot) (k : Pay) : (b.one k).length=b.kind.hit k := by
    simp only [Slot.one,Pay.hit]; split <;> rfl
  have loan (b : Slot) : b.loan.length=b.kind.hit F := by
    simp only [Slot.loan,Pay.hit]; split <;> rfl
  simp [Bins.counts,spent,payCounts,loans,payFront,len,loan]

theorem Slots.good (a : Slots T y h o r z) (pos : 0<h) :
    Good T y (stops h r z) ∧ ∀ e∈stops h r z, e.1≤h := by
  have left := a.left
  have right := a.right
  have lt := a.legal.right
  by_cases f : r.kind=NONE <;> by_cases g : z.kind=NONE <;>
    simp [Slot.park,Good,ValidParks,stops,Slot.stops,Pay.on,f,g] at left right lt ⊢ <;>
    grind

theorem slot_targets (b : Slot) (T : RootedTree) (y i : Nat) (f : Bool) :
    (b.wires T y f).map Prod.snd ++ b.loan=(b.stops i).map Prod.snd := by
  cases b with
  | mk k x v => cases k <;> cases f <;> rfl

theorem slot_cover (ax : Axis T y s h) (pk : Good T y (stops h r z)) :
    Covers (fun x => x∈(stops h r z).map Prod.snd)
      ((wires T y r z).map Prod.snd ++ loans r z) := by
  have n := (nodup_append_iff.mp (taskVertices_nodup (ascent_spine ax.vy) pk)).2.1
  have e : ((wires T y r z).map Prod.snd ++ loans r z).Perm ((stops h r z).map Prod.snd) := by
    rw [wires,stops,loans,List.map_append,List.map_append,← slot_targets r T y 1 true,
      ← slot_targets z T y h false,List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  exact ⟨e.nodup_iff.mpr n,fun _ => e.mem_iff⟩

#print axioms slot_layers
#print axioms slot_counts
#print axioms Slots.good
#print axioms slot_targets
#print axioms slot_cover

end P2775Temporal
