import TurnTransport
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {C : Region} {xs : List Nat}
theorem SideAt.reprice (vy : T.valid y) (pk : Good T y P)
    (side : ∀ x, T.valid x → C x=true → SideAt T y r x)
    (old : ∀ e∈L, SideAt T y r e.1.2)
    (away : ∀ v∈L.map Prod.snd, Tasks T y P v ∧ (r,v)∉P)
    (sub : xs ⊆ points T H C) (len : xs.length=L.length) :
    ∃ W : List Wire, W.map Prod.fst=xs.map (Prod.mk false) ∧
      W.map Prod.snd=L.map Prod.snd ∧
      travel T W + weight (T.cutTree.distance (ascent T y r)) (origins L) =
      travel T L + weight (T.cutTree.distance (ascent T y r)) xs := by
  obtain ⟨W,src,dst,org⟩ := match_batch false len
  have rule : ∀ N : List Wire, (∀ e∈N, SideAt T y r e.1.2) → N.map Prod.snd=L.map Prod.snd →
      travel T N=weight (T.cutTree.distance (ascent T y r)) (origins N) +
        weight (T.cutTree.distance (ascent T y r)) (L.map Prod.snd) := by
    intro N good eq
    rw [← eq]
    apply batch_price
    intro e m
    obtain ⟨t,p⟩ := away e.2 (by rw [← eq]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
    exact (good e m).away vy pk t p
  have bill := rule W (by
    intro e me
    obtain ⟨v,c⟩ := List.mem_filter.mp (sub (after_match src e me).2)
    exact side _ v ((Bool.and_eq_true _ _).mp c).2) dst
  rw [org] at bill
  exact ⟨W,src,dst,by rw [bill,rule _ old rfl]; omega⟩

theorem WireBatch.refill_side (part : WireBatch C false L R) (route : Routing T y P J (L++R))
    (vy : T.valid y) (vj : ValidHoles T.cutTree J)
    (side : ∀ x, T.valid x → C x=true → SideAt T y r x)
    (same : ∀ x, J x=true → C x≠true → H x=true)
    (nd : xs.Nodup) (sub : xs ⊆ points T H C)
    (src : M.map Prod.fst=xs.map (Prod.mk false)) (dst : M.map Prod.snd=L.map Prod.snd) :
    Routing T y P H (M++R) := by
  have pos : ∀ x, T.valid x → C x=true → 0<level T y x := by
    intro x vx cx
    have a := side _ vx cx
    rw [a.level_eq vy]
    obtain ⟨_,p,_⟩ := a
    exact p.positive
  apply route.refill part nd sub src dst
  · intro x mx v _
    obtain ⟨vx,b⟩ := List.mem_filter.mp (sub mx)
    obtain ⟨free,c⟩ := (Bool.and_eq_true _ _).mp b
    exact ⟨free,pos _ vx c⟩
  · intro e me can
    unfold CanSend at can ⊢
    split
    · rename_i t
      rw [if_pos t] at can
      refine ⟨can.1.imp_left ?_,can.2⟩
      intro h
      exact ⟨same _ h.1 (fun m => h.2 (pos _ (vj _ h.1) m)),h.2⟩
    · rename_i t
      rw [if_neg t] at can
      exact ⟨same _ can.1 (fun m => part.outside _ me ⟨Bool.eq_false_iff.mpr t,m⟩),can.2⟩

theorem park_alone (route : Routing T y P A (((b,z)::L)++R)) (pk : Good T y P)
    (mz : (r,z)∈P) : ∀ v∈L.map Prod.snd, Tasks T y P v ∧ (r,v)∉P := by
  intro v mv
  have m : v∈(L++R).map Prod.snd := by rw [List.map_append]; exact List.mem_append_left _ mv
  refine ⟨(route.cover v).mp (.tail _ m),fun p => ?_⟩
  have nd : (P.map Prod.fst).Nodup := List.pairwise_map.mpr (pk.2.imp fun e => Nat.ne_of_lt e)
  have eq : v=z := congrArg Prod.snd (same_key nd p mz rfl)
  exact (List.nodup_cons.mp route.unique).1 (eq ▸ m)

#print axioms SideAt.reprice
#print axioms WireBatch.refill_side
#print axioms park_alone

end P2775Temporal
