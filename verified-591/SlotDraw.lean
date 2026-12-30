import SlotSources
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

theorem Slots.used_side (a : Slots T y h o r z) (ax : Axis T y s h)
    (side : SideAt T y i x) :
    (false,x)∈(wires T y r z).map Prod.fst ↔ x∈(spent r z).G ∨ x∈(spent r z).S := by
  have no := side_not_home ax side
  have free : (false,x)∉(core T y h r.relay).map Prod.fst := by
    intro mem
    obtain ⟨e,me,eq⟩ := List.mem_map.mp mem
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp me
    have ve : v=x := by
      generalize r.relay=q at eq
      cases q with
      | none => exact congrArg Prod.snd eq
      | some j => simp only [supplyHome] at eq; split at eq
                  · simp at eq
                  · exact congrArg Prod.snd eq
    exact no (ve ▸ mv)
  have eq := (a.sources ax).mem_iff (a:=(false,x))
  simpa [List.map_append,free,no,Bins.debits] using eq

theorem used_turn (T : RootedTree) (y x : Nat) (r z : Slot) :
    (r.relay≠some x ∧ (true,x)∉(wires T y r z).map Prod.fst) ↔ x∉(spent r z).Y := by
  have f : (true,x)∉(r.wires T y true).map Prod.fst := by
    cases r with | mk k u v => cases k <;> simp [Slot.wires]
  have g : (true,x)∈(z.wires T y false).map Prod.fst ↔ x∈z.one Y := by
    cases z with | mk k u v => cases k <;> simp [Slot.wires,Slot.one]
  have l : r.relay=some x ↔ x∈r.one Y := by
    unfold Slot.relay Slot.one
    split <;> simp [eq_comm]
  simp [spent,wires,f,g,ne_eq,l]

theorem split_filter {xs ys : List Nat} {p : Nat → Bool} (nx : xs.Nodup) (ny : ys.Nodup)
    (sub : ys ⊆ xs) (e : ∀ x∈xs, p x=true ↔ x∉ys) :
    xs.Perm (ys ++ xs.filter p) := by
  have eq : xs.filter p=xs.filter (fun z => !ys.contains z) := List.filter_congr fun x mx =>
    Bool.eq_iff_iff.mpr (by simp [e x mx])
  rw [eq]
  exact split_subset ny nx sub

theorem Slots.draw (a : Slots T y h o r z) (ax : Axis T y s h) (inv : Inventory T y s h A o)
    (nd : ((core T y h r.relay ++ wires T y r z).map Prod.fst).Nodup) :
    Draw o (spent r z) (stillHere (wires T y r z) r.relay o) := by
  obtain ⟨ng,ns,ny⟩ := (a.distinct ax inv).mp nd
  obtain ⟨sg,ss,sy⟩ := a.sub
  have dis := (nodup_append_iff.mp (inv.sep ax.vy)).2.2
  refine ⟨split_filter inv.peer.unique ng sg ?_,split_filter inv.other.unique ns ss ?_,
    split_filter inv.turn.unique ny sy ?_⟩
  · intro x mx
    have no : x∉(spent r z).S := fun m => dis x mx x (ss m) rfl
    simp [a.used_side ax ((inv.peer.mem _).mp mx).2,no]
  · intro x mx
    have no : x∉(spent r z).G := fun m => dis x (sg m) x mx rfl
    simp [a.used_side ax ((inv.other.mem _).mp mx).2.2,no]
  · intro x _
    rw [decide_eq_true_eq,used_turn]

theorem Draw.rest_perm {b t' : Bins} (d : Draw o b t) (e : Draw o b t') :
    t.G.Perm t'.G ∧ t.S.Perm t'.S ∧ t.Y.Perm t'.Y := by
  have aux {l r s u : List Nat} (p : l.Perm (r++s)) (q : l.Perm (r++u)) : s.Perm u := by
    apply List.perm_iff_count.mpr
    intro x
    have a := List.perm_iff_count.mp (p.symm.trans q) x
    simpa using a
  exact ⟨aux d.peer e.peer,aux d.other e.other,aux d.turn e.turn⟩

#print axioms Slots.used_side
#print axioms used_turn
#print axioms split_filter
#print axioms Slots.draw
#print axioms Draw.rest_perm

end P2775Temporal
