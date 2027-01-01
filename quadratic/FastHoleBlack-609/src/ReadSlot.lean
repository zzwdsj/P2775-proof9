import SlotQuote
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

-- A single occupied layer, selected from the original cover.
structure Found (T : RootedTree) (y h : Nat) (o : Bins) (P : List ParkEntry)
    (R : List Wire) (c : List Nat) (q : Option Nat) (f : Bool) (i v : Nat) (b : Slot) : Prop where
  stop : b.stops i=[(i,v)]
  has : b.has o
  wire : b.wires T y f ⊆ R
  loan : b.loan ⊆ c
  relay : f=true → b.relay=q
  rule : b.kind=Y → 1<h ∧ 1∈layers P

theorem StationModes.read (m : StationModes T y h P A q R c)
    (inv : Inventory T y s h A o) (pk : Good T y P) (vy : T.valid y)
    (mem : (i,v)∈P) (f : Bool) (idx : if f then i=1 else i=h ∧ 1<h) :
    ∃ b, Found T y h o P R c q f i v b := by
  have lev : level T y v=i := parking_projection (ascent_spine vy) (pk.1 _ mem).2
  have one : 1=i → 1∈layers P := fun e => List.mem_map.mpr ⟨_,mem,e.symm⟩
  by_cases relay : f=true ∧ q≠none
  · obtain ⟨rfl,nq⟩ := relay
    cases q with
    | none => contradiction
    | some x =>
      have eq : i=1 := idx
      clear lev
      subst i
      obtain ⟨two,w,mw,pay⟩ := m.support x rfl
      have nd : (P.map Prod.fst).Nodup :=
        List.pairwise_map.mpr (pk.2.imp fun lt => Nat.ne_of_lt lt)
      have ev : v=w := congrArg Prod.snd (same_key nd mem mw rfl)
      subst w
      refine ⟨⟨Y,x,v⟩,rfl,?_,?_,by simp [Slot.loan],fun _ => rfl,fun _ => ⟨two,one rfl⟩⟩
      · simpa [Slot.has] using (inv.turn.mem _).mpr (m.release x rfl)
      · simpa [Slot.wires] using pay
  have nq : f=true → q=none := fun e => Classical.byContradiction fun n => relay ⟨e,n⟩
  have cov := (m.cover.2 v).mpr (List.mem_map.mpr ⟨_,mem,rfl⟩)
  rcases List.mem_append.mp cov with paid|loan
  · obtain ⟨⟨⟨b,x⟩,v'⟩,me,eq⟩ := List.mem_map.mp paid
    change v'=v at eq
    subst v'
    rcases m.modes _ me with ⟨flag,free,side⟩|⟨flag,free,zero,u,lt,mh⟩
    · change b=false at flag
      subst b
      rcases side with g|s'|⟨_,non,_,p⟩
      · refine ⟨⟨G,x,v⟩,rfl,?_,?_,by simp [Slot.loan],fun e => (nq e).symm,by simp⟩
        · simpa [Slot.has] using (inv.peer.mem _).mpr ⟨free,g⟩
        · simpa [Slot.wires] using me
      · refine ⟨⟨S,x,v⟩,rfl,?_,?_,by simp [Slot.loan],fun e => (nq e).symm,by simp⟩
        · simpa [Slot.has] using (inv.other.mem _).mpr ⟨free,s'⟩
        · simpa [Slot.wires] using me
      · have l : level T y v=1 := parking_projection (ascent_spine vy) (pk.1 _ p).2
        cases f
        · simp at idx; omega
        · exact False.elim (non (nq rfl))
    · change b=true at flag
      subst b
      have l : level T y v=h := parking_projection (ascent_spine vy) (pk.1 _ mh).2
      cases f
      · refine ⟨⟨Y,x,v⟩,rfl,?_,?_,by simp [Slot.loan],by simp,fun _ => ⟨lt,u⟩⟩
        · simpa [Slot.has] using (inv.turn.mem _).mpr ⟨free,zero⟩
        · simpa [Slot.wires] using me
      · simp at idx; omega
  · exact ⟨⟨F,0,v⟩,rfl,by simp [Slot.has],by simp [Slot.wires],by simpa [Slot.loan] using loan,
      fun e => (nq e).symm,by simp⟩

#print axioms StationModes.read

end P2775Temporal
