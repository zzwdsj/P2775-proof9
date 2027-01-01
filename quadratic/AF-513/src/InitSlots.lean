import StopRule
namespace P2775Temporal
namespace Scan
variable {M : Nat} {t u : EntryState}
def InBox (M : Nat) (t : EntryState) :=
  t.a<M ∧ t.l<M ∧ -2≤t.b ∧ t.b≤0

def initId (M : Nat) (t : EntryState) :=
  addr M M (2*(-t.b).toNat+t.need.toNat) t.a t.l

def decode (j a l : Nat) : EntryState := ⟨a,l,-((j/2:Nat):Int),decide (j%2=1)⟩

def initStates (M : Nat) :=
  (List.range 6).flatMap fun j => (List.range M).flatMap fun a =>
    (List.range M).map (decode j a)

theorem init_slots (h : InBox M t) : initId M t<6*M*M :=
  init_safe (by unfold InBox at h; omega) _ h.1 h.2.1
#print axioms init_slots

theorem init_inj (h : InBox M t) (g : InBox M u) (e : initId M t=initId M u) : t=u := by
  obtain ⟨j,a,l⟩ := addr_inj h.1 g.1 h.2.1 g.2.1 e
  rcases t with ⟨_,_,_,b⟩
  rcases u with ⟨_,_,_,c⟩
  cases b <;> cases c <;> simp [InBox] at * <;> omega
#print axioms init_inj

theorem init_scan : t∈initStates M ↔ InBox M t := by
  simp only [initStates,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,a,ha,l,hl,rfl⟩
    simp only [InBox,decode]
    omega
  · rcases t with ⟨a,l,b,h⟩
    simp only [InBox]
    rintro ⟨ha,hl,hb,hu⟩
    refine ⟨2*(-b).toNat+h.toNat,?_,a,ha,l,hl,?_⟩ <;>
      cases h <;> simp [decode] <;> omega
#print axioms init_scan
end Scan
end P2775Temporal
