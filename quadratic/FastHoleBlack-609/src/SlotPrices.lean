import SlotAssign
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

theorem zero_own (T : RootedTree) (l : List Nat) : travel T (l.map Own)=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change T.cutTree.distance x x + travel T (l.map Own)=0
    simp [ih,CutTree.distance,dist_diag]

theorem relay_cost (ax : Axis T y s h) (two : 2≤h) (x : Nat) :
    travel T (core T y h (some x))=T.cutTree.distance x (ascent T y 2) := by
  obtain ⟨l,p⟩ := pull_front (show ascent T y 2∈home T y h from
    mainRange_mem.mpr ⟨2,by decide,by omega,rfl⟩)
  have no := (List.nodup_cons.mp (p.nodup_iff.mp (home_nd ax))).1
  have e : l.map (supplyHome T y (some x))=l.map Own := List.map_congr_left fun z mz => by
    have ne : z≠ascent T y 2 := fun eq => no (eq ▸ mz)
    simp [supplyHome,ne]
  rw [core,travel_perm T (p.map _),List.map_cons,e]
  rw [show supplyHome T y (some x) (ascent T y 2)=((true,x),ascent T y 2) by simp [supplyHome]]
  exact (congrArg (T.cutTree.distance x (ascent T y 2) + ·) (zero_own T l)).trans (Nat.add_zero _)

theorem local_quote (p : Parking T.cutTree (ascent T y) (T.dep y) i v) :
    T.cutTree.distance (ascent T y i) x ≤ T.cutTree.distance x v+1 ∧
    (Inside T (ascent T y i) v x →
      T.cutTree.distance (ascent T y i) x = T.cutTree.distance x v+1) := by
  have tri := dist_triangle T.cutTree.cuts (ascent T y i) v x
  rw [p.edge.2.2,dist_symm _ v x,Nat.add_comm] at tri
  refine ⟨tri,fun m => ?_⟩
  unfold CutTree.distance
  rw [dist_symm _ x v]
  exact m

def Slot.base (r : Slot) (T : RootedTree) (y s : Nat) :=
  weight (T.cutTree.distance (ascent T y 1)) (r.one G) +
  weight (T.cutTree.distance s) (r.one S) +
  weight (T.cutTree.distance (ascent T y 1)) (r.one Y)

theorem base_sum (r z : Slot) (T : RootedTree) (y s : Nat) :
    (spent r z).fee T y s=r.base T y s+z.base T y s := by
  simp only [Bins.fee,spent,weight_append,Slot.base]
  omega

def priceU (T : RootedTree) (y s h : Nat) (r : Slot) :=
  travel T (core T y h r.relay) + travel T (r.wires T y true) + weight (T.cutTree.distance s) r.loan

def priceS (T : RootedTree) (y s : Nat) (z : Slot) :=
  travel T (z.wires T y false) + weight (T.cutTree.distance s) z.loan

theorem Slots.quoteU (a : Slots T y h o r z) (inv : Inventory T y s h A o)
    (sp : RearSpan T y s h A) (ns : s≠T.root) :
    let e := r.base T y s + r.kind.extra h true
    let f := priceU T y s h r + r.kind.hit G
    e≤f ∧ (r.localAt T y 1 G → e=f) := by
  have ax := sp.axis ns
  have pos := sp.positive
  have none : travel T (core T y h none)=0 := zero_own T _
  have pk := (a.good pos).1
  have step := a.srcU
  cases r with
  | mk k x v =>
    cases k <;> simp [priceU,Slot.relay,Slot.base,Slot.one,Slot.wires,Slot.loan,Pay.hit,Pay.extra,
      Slot.localAt,none,show travel T []=0 from rfl,weight] at ⊢
    · exact local_quote (a.left (by simp))
    · obtain ⟨_,lt,b⟩ := (inv.other.mem _).mp (step.2.1 rfl)
      have e := b.other_price sp.start (a.left (by simp)) (by omega)
      rw [ax.top] at e
      simp only [travel,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,spanFee] 
      dsimp only at e
      omega
    · have two := a.legal.relay rfl
      have e := sp.loan_price pk (z:=v) (by simp [stops,Slot.stops,Pay.on]) (by decide : 1<2) two
        ((inv.turn.mem _).mp (step.2.2 rfl)).2
      dsimp only at e
      rw [relay_cost ax two]
      simp only [travel,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,spanFee]
      omega
    · have e := ax.park_depth pos (a.left (by simp))
      dsimp only at e
      omega

#print axioms zero_own
#print axioms relay_cost
#print axioms local_quote
#print axioms base_sum
#print axioms Slots.quoteU

end P2775Temporal
