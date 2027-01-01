import SlotDraw
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

theorem Slots.support (a : Slots T y h o r z) :
    Supported T y h (stops h r z) (wires T y r z) r.relay := by
  intro x e
  by_cases k : r.kind=Y
  · exact ⟨a.legal.relay k,r.dst,by simp [stops,Slot.stops,Pay.on,k],
      by simp [wires,Slot.wires,k]⟩
  · simp [Slot.relay,k] at e

theorem Slots.modes (a : Slots T y h o r z) (inv : Inventory T y s h A o)
    (sp : RearSpan T y s h A) :
    ∀ e∈wires T y r z, ParkMode T y h (stops h r z) A r.relay e := by
  intro e m
  have side (b : Slot) (src : b.has o) (k : b.kind=G ∨ b.kind=S) :
      ParkMode T y h (stops h r z) A r.relay ((false,b.src),b.dst) := by
    rcases k with g|s'
    · obtain ⟨f,p⟩ := (inv.peer.mem _).mp (src.1 g)
      exact .inl ⟨rfl,f,.inl p⟩
    · obtain ⟨f,p⟩ := (inv.other.mem _).mp (src.2.1 s')
      exact .inl ⟨rfl,f,.inr (.inl p)⟩
  rcases List.mem_append.mp m with m|m
  · cases k : r.kind <;> simp [Slot.wires,k] at m <;> subst e
    · exact side r a.srcU (.inl k)
    · exact side r a.srcU (.inr k)
    · have two := a.legal.relay k
      exact .inl ⟨rfl,sp.free 2 (by decide) two,.inr (.inr ⟨two,by simp [Slot.relay,k],rfl,
        by simp [stops,Slot.stops,Pay.on,k]⟩)⟩
  · cases k : z.kind <;> simp [Slot.wires,k] at m <;> subst e
    · exact side z a.srcS (.inl k)
    · exact side z a.srcS (.inr k)
    · obtain ⟨f,p⟩ := (inv.turn.mem _).mp (a.srcS.2.2 k)
      exact .inr ⟨rfl,f,p,by simp [slot_layers,payLayers,Pay.on,a.legal.direct k],
        (a.legal.right (by simp [k])).1,by simp [stops,Slot.stops,Pay.on,k]⟩

theorem Slots.build (a : Slots T y h o r z) (inv : Inventory T y s h A o)
    (sp : RearSpan T y s h A) (ns : s≠T.root)
    (draw : Draw o (spent r z) t) :
    StationModes T y h (stops h r z) A r.relay (wires T y r z) (loans r z) := by
  have ax := sp.axis ns
  refine ⟨slot_cover ax (a.good sp.positive).1,a.support,?_,(a.distinct ax inv).mpr
    ⟨(nodup_append_iff.mp (draw.peer.nodup_iff.mp inv.peer.unique)).1,
     (nodup_append_iff.mp (draw.other.nodup_iff.mp inv.other.unique)).1,
     (nodup_append_iff.mp (draw.turn.nodup_iff.mp inv.turn.unique)).1⟩,a.modes inv sp⟩
  intro x e
  by_cases k : r.kind=Y
  · simp [Slot.relay,k] at e
    rw [← e]
    exact (inv.turn.mem _).mp (a.srcU.2.2 k)
  · simp [Slot.relay,k] at e

#print axioms Slots.support
#print axioms Slots.modes
#print axioms Slots.build

end P2775Temporal
