import CountEntry
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {need : Bool} {d : List Nat}

theorem CountEntry.real (e : CountEntry T s A need d y h H n)
    (vs : T.valid s) (ns : s≠T.root) (va : ValidHoles T.cutTree A) (ha : A s=true)
    (don : Donate T s A need D k) :
    ∃ J, NetEntry T s A d y J (n+k) ∧ SameFront T s J D ∧
      ∀ x, back T s (T.par s) x=true → H x=J x := by
  cases e with
  | direct =>
    cases don
    exact ⟨_,.direct,fun _ _ => rfl,fun _ _ => rfl⟩
  | @child y vy f cy pos =>
    cases don
    obtain ⟨J,b,ch,fee⟩ := child_adjusted vs ns vy cy va ha pos
    refine ⟨J,by rw [Nat.add_zero,← fee]; exact .child f cy b,b.front vs ns (.last cy),?_⟩
    apply (shallow_layout vs ns vy cy).identify va b.valid ch
    · intro z m
      obtain rfl := beq_iff_eq.mp m
      exact b.clear _ (by simp)
    · intro z m out
      rw [m] at out
      contradiction
  | @probe y m g vy np f cy pos cm cg total =>
    have edge : T.cutTree.edge s (T.par s) :=
      rooted_edge_to_cut T ⟨vs,T.parent_mem s vs ns,.inl ⟨ns,rfl⟩⟩
    obtain ⟨J,b,ch,fee⟩ := (don.real vs ns).adjusted edge ns vy cy va ha pos cm cg total
    refine ⟨J,?_,b.front ns,?_⟩
    · have eq : forkPrice T A s y m g=crossingPrice T A J s y+innerBill T D J [y] := by
        rw [forkPrice,crossingPrice,ch.countY,fee]
      rw [eq,Nat.add_comm]
      exact .probe ns np f cy b
    · apply (shallow_layout vs ns vy cy).identify va b.valid ch
      · intro z m
        obtain rfl := beq_iff_eq.mp m
        exact b.clear.2.1
      · intro z m out
        rw [m] at out
        contradiction
  | @deep l u y a r m g deep f cy walk head pos cm cg total =>
    cases don
    obtain ⟨J,b,ch,fee⟩ := deep.adjusted cy walk vs va ha pos cm cg total
    refine ⟨J,?_,b.front vs ns (by simpa using deep.down (.last cy)),?_⟩
    · have eq : forkPrice T A u y m g=crossingPrice T A J u y+innerBill T A J (l++[u,y]) := by
        rw [forkPrice,crossingPrice,ch.countY,fee]
      rw [Nat.add_zero,eq,← Nat.add_assoc]
      exact .deep deep f cy b
    · apply (deep.layout (Walk.valid_vertices walk vs) head cy).identify va b.valid ch
      · intro z m
        apply b.clear
        simp [chainRegion] at m
        simp
        exact .inr (m.imp_right Or.inl)
      · exact fun z _ => (b.limb_balance head).outside z

theorem BalancedOn.enlarge {C V : Region} (b : BalancedOn T A B C)
    (sub : ∀ z, C z=true → V z=true) : BalancedOn T A B V := by
  constructor
  · rw [volume_sub A V C sub,volume_sub B V C sub,b.balance]
    congr 1
    apply volume_congr
    intro x m
    simp only [minusRegion,Bool.and_eq_true,Bool.not_eq_true'] at m
    exact b.outside x m.2
  · intro z out
    exact b.outside z (Bool.eq_false_iff.mpr fun m => Bool.noConfusion ((sub z m).symm.trans out))

#print axioms CountEntry.real
#print axioms BalancedOn.enlarge

end P2775Temporal
