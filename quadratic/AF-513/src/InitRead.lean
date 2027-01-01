import InitFill
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

def readInit (M : Nat) (L : Calls) : Calls :=
  let a := fillInit M L
  ((initStates M).filter fun t => a (initId M t)<infCost).map fun t => (t,a (initId M t))

theorem read_spec {M : Nat} {L : Calls} (ok : InitOK M L) :
    pricesOf (readInit M L)=cheapest (pricesOf L) := by
  funext t c
  apply propext
  simp only [pricesOf,readInit,List.mem_map,List.mem_filter,init_scan,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨u,⟨h,b⟩,rfl,rfl⟩
    exact (init_min ok h).mp ⟨b,rfl⟩
  · intro m
    have h := (ok t c m.1).1
    obtain ⟨b,e⟩ := (init_min ok h).mpr m
    exact ⟨t,⟨h,b⟩,rfl,e⟩
#print axioms read_spec

def initWidth (T : RootedTree) (s : Nat) (A : Holes) :=
  min ((rearPoints T s A).length+2) ((rows T s A).map targets).sum+1

theorem init_ready {A : Holes} {B : Nat} {skip : EntryState → Nat → Prop} {L : Calls}
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (hi : T.vertices.length<1000) (eq : pricesOf L=entriesFor T s A B skip) :
    pricesOf (readInit (initWidth T s A) L)=cheapest (entriesFor T s A B skip) := by
  rw [← eq]
  apply read_spec
  intro t c m
  change pricesOf L t c at m
  rw [eq] at m
  obtain ⟨off,w,_,_,_⟩ := m
  obtain ⟨_,neg,cl,_⟩ := offer_width off vs ns va ha
  have := (capacity_totals vs va).1
  have := offer_size off vs ns va ha (by omega)
  have := (int_margin _ hi).1
  rw [Nat.mul_assoc 100] at this
  unfold left at cl
  unfold InBox initWidth
  omega
#print axioms init_ready
end Scan
end P2775Temporal
