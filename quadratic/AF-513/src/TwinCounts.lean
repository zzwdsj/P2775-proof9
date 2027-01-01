import ForkVectors
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

structure Twins (G : Adj T) (A : Holes) (u y v : Nat) : Prop where
  valid : T.valid u
  ne : u≠T.root
  left : y∈G.kids u
  right : v∈G.kids u
  eq : G.vectors A u y=G.vectors A u v

variable {G : Adj T}
theorem Twins.sizes (h : Twins G A u y v) :
    volume T A (limb T u y)=volume T A (limb T u v) ∧
    volume T A (siblings T u y)=volume T A (siblings T u v) ∧
    T.vertices.countP (limb T u y)=T.vertices.countP (limb T u v) ∧
    T.vertices.countP (siblings T u y)=T.vertices.countP (siblings T u v) := by
  have a := G.vector_counts A h.valid h.ne h.left
  have b := G.vector_counts A h.valid h.ne h.right
  rw [h.eq] at a
  omega
#print axioms Twins.sizes

theorem Twins.price (h : Twins G A u y v) (m g : Nat) :
    forkPrice T A u y m g=forkPrice T A u v m g := by
  have a := G.vector_adjust A h.valid h.ne h.left m g
  have b := G.vector_adjust A h.valid h.ne h.right m g
  rw [h.eq,b] at a
  rw [forkPrice,forkPrice,h.sizes.1,(Prod.mk.inj a).1]
#print axioms Twins.price

def reTip (v : Nat) (f : ForkInput) : ForkInput := {f with y:=v}

theorem Twins.loop (h : Twins G A u y v) (d : Nat) (fixed : Bool)
    (mk : Nat → Nat → Nat → Nat → ForkInput)
    (matchTip : ∀ m g p, reTip v (mk y m g p)=mk v m g p)
    {f : ForkInput} (m : f∈mLoop T A u y d fixed
      (fun k g => mk y k g (forkPrice T A u y k g))) :
    reTip v f∈mLoop T A u v d fixed (fun k g => mk v k g (forkPrice T A u v k g)) := by
  rw [m_loop] at m ⊢
  obtain ⟨k,g,lo,hi,hg,eq,fix,rfl⟩ := m
  obtain ⟨a,b,c,e⟩ := h.sizes
  simp only [a,b,c,e] at hi hg eq fix
  exact ⟨k,g,lo,hi,hg,eq,fix,by rw [matchTip,h.price]⟩
#print axioms Twins.loop
end Scan
end P2775Temporal
