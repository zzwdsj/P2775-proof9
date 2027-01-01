import FrontDonation
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h : Nat} {A B : Holes} {P Q : List ParkEntry}
variable {L M N : List Wire} {b : Supply} {v : Nat}
variable {R U K I F : List Wire} {D : Holes}

variable {H : Holes} {d : List Nat} {need : Bool} {p l c f : Nat}

-- The probe witness gives a feasible rear board. Its donor is not charged or fixed here.
inductive Ticket (T : RootedTree) (s : Nat) (A : Holes) :
    Bool → List Nat → Nat → Holes → Nat → Prop where
  | plain {d y H p} : NetEntry T s A d y H p → SameFront T s H A →
      Ticket T s A false d y H p
  | probe {y D H k} : s≠T.root → T.par s≠T.root → (∀ b, ForkAt T s b) →
      Child T.par T.root s y → ProbeBoard T s (T.par s) y A D H k →
      Ticket T s A (!(A (T.par s))) [T.par s,s,y] y H (totalBill T D H)

theorem NetEntry.ticket (g : NetEntry T s A d y H n) (vs : T.valid s) (ns : s≠T.root) :
    ∃ need D k p, Ticket T s A need d y H p ∧ Donate T s A need D k ∧
      SameFront T s H D ∧ n=p+k := by
  cases g with
  | direct =>
    exact ⟨_,_,_,_,.plain .direct (fun _ _ => rfl),.none,fun _ _ => rfl,rfl⟩
  | child f cy b =>
    have eq := b.front vs ns (.last cy)
    exact ⟨_,_,_,_,.plain (.child f cy b) eq,.none,eq,rfl⟩
  | deep deep f cy b =>
    have eq := b.front vs ns (by simpa using deep.down (.last cy))
    exact ⟨_,_,_,_,.plain (.deep deep f cy b) eq,.none,eq,rfl⟩
  | probe ns np f cy b =>
    exact ⟨_,_,_,_,.probe ns np f cy b,b.donation.defer vs ns,b.front ns,
      by rw [b.probe_bill cy,Nat.add_comm]⟩

theorem Ticket.redeem (g : Ticket T s A need d y H p) (don : Donate T s A need D k)
    (va : ValidHoles T.cutTree A) (ha : A s=true) :
    ∃ J i, NetEntry T s A d y J i ∧ SameFront T s J D ∧ i≤p+k ∧
      ∀ x, back T s (T.par s) x=true → H x=J x := by
  cases g with
  | plain t eq =>
    cases don
    exact ⟨_,_,t,eq,Nat.le_refl _,fun _ _ => rfl⟩
  | probe ns np f cy b =>
    obtain ⟨J,j,keep,le⟩ := b.switch va ha (don.real b.edge.1 ns)
    exact ⟨_,_,.probe ns np f cy j,j.front ns,by rw [← j.probe_bill cy]; omega,keep⟩

theorem RearCost.congr (axis : Axis T y s h)
    (keep : ∀ x, back T s (T.par s) x=true → A x=B x)
    (r : RearCost T y s h P A a l c p) :
    RearCost T y s h P B a l c p := by
  obtain ⟨R,u,t,i,g,ua,tl,ic,price⟩ := r
  have eq : ∀ x, level T y x≤h → A x=B x := by
    intro x low
    have out : ¬Inside T s (T.par s) x := by
      rw [← front_level axis.vs axis.ne,axis.proj]
      omega
    exact keep _ (by simp [back,Bool.eq_false_iff.mpr (mt limb_true.mp out)])
  have stock : ∀ b, RearStock T y h P A b → RearStock T y h P B b := by
    intro b bg
    unfold RearStock at *
    rw [← eq _ bg.1]
    exact bg
  refine ⟨R,u,t,i,⟨g.distinct,g.tasks,?_,fun b m => ⟨stock b (g.ready _ m).1,(g.ready _ m).2⟩,
    fun b m => ⟨stock b (g.locked _ m).1,(g.locked _ m).2⟩⟩,ua,tl,ic,price⟩
  intro e he
  obtain ⟨lo,can⟩ := g.pair _ he
  exact ⟨lo,by rw [CanSend,← eq _ lo]; exact can⟩

theorem NetEntry.axis {d H} (g : NetEntry T s A d y H n) (vs : T.valid s) (ns : s≠T.root) :
    ∃ h, Axis T y s h ∧ (h=0 ∨ RearSpan T y s h H) := by
  by_cases eq : y=s
  · subst y
    exact ⟨0,⟨vs,Nat.zero_le _,rfl,ns⟩,.inl rfl⟩
  obtain ⟨h,sp⟩ := g.span eq
  exact ⟨h,sp.axis ns,.inr sp⟩

-- CHECKPOINT NetEntry.ticket、Ticket.redeem、RearCost.congr 将前探捐出费完整移到前方，重新选捐者不影响后方匹配。
#print axioms NetEntry.ticket
#print axioms Ticket.redeem
#print axioms RearCost.congr
end P2775Temporal
