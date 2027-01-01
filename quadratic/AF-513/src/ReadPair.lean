import ReadSlot
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

open Pay
variable {r z : Slot} {o t : Bins}

def atLayer (i : Nat) (v : Option Nat) : List ParkEntry := v.toList.map (Prod.mk i)

theorem pair_shape (sp : RearSpan T y s h A) (ns : s≠T.root)
    (pk : Good T y P) (low : ∀ e∈P, e.1≤h) :
    ∃ u v, P=atLayer 1 u ++ atLayer h v ∧ (v≠none → 1<h) := by
  have d : Divide T y s h P [] := ⟨sp.axis ns,pk,low,by simp [Good,ValidParks]⟩
  have size := d.at_most_two (.inr sp)
  have b (e : ParkEntry) (m : e∈P) : e.1=1 ∨ (e.1=h ∧ 1<h) := by
    have hi := low e m
    have pos := (pk.1 e m).1
    by_cases l : e.1<h
    · exact .inl (sp.layers_only pk (List.mem_map.mpr ⟨_,m,rfl⟩) l)
    · omega
  match P with
  | [] => exact ⟨none,none,rfl,by simp⟩
  | [(i,x)] =>
    rcases b _ (.head _) with l|⟨l,lt⟩
    · change i=1 at l
      subst i; exact ⟨some x,none,rfl,by simp⟩
    · change i=h at l
      subst i; exact ⟨none,some x,rfl,fun _ => lt⟩
  | (i,x)::(j,z)::rest =>
    have a := b _ (.head _)
    have w := b _ (.tail _ (.head _))
    have lt := (List.pairwise_cons.mp pk.2).1 _ (.head _)
    simp only [List.length_cons] at size
    have nil := List.length_eq_zero_iff.mp (show rest.length=0 by omega)
    dsimp only at a w lt
    exact ⟨some x,some z,by rw [show i=1 by omega,show j=h by omega,nil]; rfl,by intros; omega⟩

structure ReadAt (T : RootedTree) (y h : Nat) (o : Bins) (P : List ParkEntry)
    (R : List Wire) (c : List Nat) (q : Option Nat) (f : Bool) (i : Nat)
    (v : Option Nat) (b : Slot) : Prop where
  stop : b.stops i=atLayer i v
  has : b.has o
  wire : b.wires T y f ⊆ R
  loan : b.loan ⊆ c
  relay : f=true → b.relay=q
  rule : b.kind=Y → 1<h ∧ 1∈layers P

theorem StationModes.readAt (m : StationModes T y h P A q R c) (inv : Inventory T y s h A o)
    (pk : Good T y P) (vy : T.valid y) (f : Bool) (i : Nat) (v : Option Nat)
    (sub : atLayer i v ⊆ P) (idx : v≠none → if f then i=1 else i=h ∧ 1<h)
    (empty : v=none → f=true → 1∉layers P) :
    ∃ b, ReadAt T y h o P R c q f i v b := by
  cases v with
  | some x =>
    obtain ⟨b,g⟩ := m.read inv pk vy (show (i,x)∈P from sub (.head _)) f (idx (by simp))
    exact ⟨b,g.stop,g.has,g.wire,g.loan,g.relay,g.rule⟩
  | none =>
    refine ⟨⟨NONE,0,0⟩,rfl,by simp [Slot.has],by simp [Slot.wires],by simp [Slot.loan],?_,by simp⟩
    intro eq
    cases q with
    | none => rfl
    | some x =>
      obtain ⟨_,w,mw,_⟩ := m.support x rfl
      exact False.elim (empty rfl eq (List.mem_map.mpr ⟨_,mw,rfl⟩))

theorem StationModes.pair (m : StationModes T y h P A q R c) (inv : Inventory T y s h A o)
    (sp : RearSpan T y s h A) (ns : s≠T.root) (pk : Good T y P) (low : ∀ e∈P, e.1≤h) :
    ∃ r z, P=stops h r z ∧ Slots T y h o r z ∧ r.relay=q ∧
      wires T y r z ⊆ R ∧ loans r z ⊆ c := by
  obtain ⟨u,v,eq,lt⟩ := pair_shape sp ns pk low
  have no (e : u=none) : 1∉layers P := by
    rw [eq,e]
    cases v with
    | none => simp [layers,atLayer]
    | some w => simp [layers,atLayer,show 1≠h from Nat.ne_of_lt (lt (by simp))]
  obtain ⟨r,a⟩ := m.readAt inv pk sp.start true 1 u (by rw [eq]; exact List.subset_append_left _ _)
    (by simp) (fun e _ => no e)
  obtain ⟨z,b⟩ := m.readAt inv pk sp.start false h v (by rw [eq]; exact List.subset_append_right _ _)
    (by simpa using lt) (by simp)
  have shape : P=stops h r z := by rw [stops,a.stop,b.stop,eq]
  have pr : r.park T y 1 := fun e => (pk.1 (1,r.dst) (by rw [shape]; simp [stops,Slot.stops,Pay.on,e])).2
  have pz : z.park T y h := fun e => (pk.1 (h,z.dst) (by rw [shape]; simp [stops,Slot.stops,Pay.on,e])).2
  have right (e : z.kind≠NONE) : 1<h := lt (fun f => by
    have := b.stop; simp [f,atLayer,Slot.stops,Pay.on,e] at this)
  have direct (e : z.kind=Y) : r.kind≠NONE := by
    intro f
    apply no _ (b.rule e).2
    have t := a.stop
    cases u with
    | none => rfl
    | some x => simp [Slot.stops,Pay.on,f,atLayer] at t
  exact ⟨r,z,shape,⟨⟨fun e => ⟨_,pr e⟩,fun e => ⟨right e,_,pz e⟩,
    fun e => (a.rule e).1,direct⟩,pr,pz,a.has,b.has⟩,a.relay rfl,
    List.append_subset.mpr ⟨a.wire,b.wire⟩,List.append_subset.mpr ⟨a.loan,b.loan⟩⟩

#print axioms pair_shape
#print axioms StationModes.readAt
#print axioms StationModes.pair

end P2775Temporal
