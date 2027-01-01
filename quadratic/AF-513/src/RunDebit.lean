import RunDraw
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {es : List Receipt}

theorem offer_debit (offer : ArithmeticOffer T s A t n) :
    t.b≤0 ∧ (t.need=true → A (T.par s)=false) := by
  rcases offer with ⟨no,_,b,_⟩|⟨y,h,m,g,base,r,z,f,_,b,_⟩
  · simp [b,no]
  · refine ⟨by omega,?_⟩
    generalize eq : t.need=flag at f
    cases f <;> simp
#print axioms offer_debit

theorem Replay.positive (g : Replay T s A t (rows T s A) es n) (m : x∈names es) :
    0<level T s x := by
  have h := g.locate m
  rw [row_indices,List.mem_range'_1] at h
  exact h.1
#print axioms Replay.positive

theorem Replay.debit (g : Replay T s A t (rows T s A) es n)
    (blocked : t.need=true → A (T.par s)=false) :
    ∃ E, Donate T s A t.need E (charge T s (es.flatMap Receipt.give)) ∧
      (es.flatMap Receipt.supply).Nodup ∧
      ∀ x∈es.flatMap Receipt.supply, E x=true ∧ 0<level T s x := by
  have nd := g.distinct (by rw [row_indices]; exact List.nodup_range')
  obtain ⟨nu,_,apart⟩ := nodup_append_iff.mp nd
  have len := g.once.1
  have pos : ∀ x∈es.flatMap Receipt.supply, 0<level T s x :=
    fun x m => g.positive (List.mem_append_left _ m)
  cases e : t.need with
  | false =>
    rw [e] at len
    have no : es.flatMap Receipt.give=[] := List.length_eq_zero_iff.mp len
    rw [no]
    refine ⟨A,.none,nu,fun x m => ⟨?_,pos x m⟩⟩
    exact (g.available.2 x m).resolve_right (fun a => Bool.noConfusion (e.symm.trans a.2))
  | true =>
    rw [e] at len
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp len
    have mem : v∈es.flatMap Receipt.give := by rw [hv]; exact .head _
    have free := g.available.1 v mem
    have pv := g.positive (List.mem_append_right _ mem)
    have cost : charge T s (es.flatMap Receipt.give)=T.cutTree.distance v (T.par s) := by
      rw [hv]
      change T.cutTree.distance (T.par s) v+0=_
      exact dist_symm _ _ _
    rw [cost]
    refine ⟨_,.give (blocked e) free pv,nu,fun x m => ⟨?_,pos x m⟩⟩
    have ne := apart x m v mem
    rcases g.available.2 x m with f|⟨a,_⟩
    · simp [shift,ne,f]
    · simp only [shift,if_neg ne,if_pos a]
#print axioms Replay.debit

theorem run_stock (vs : T.valid s) (va : ValidHoles T.cutTree A)
    (offer : ArithmeticOffer T s A t d) (run : Run t (rows T s A) n) :
    ∃ es E fee, Replay T s A t (rows T s A) es n ∧ Donate T s A t.need E fee ∧
      (es.flatMap Receipt.give).length=t.need.toNat ∧
      (es.flatMap Receipt.supply).Nodup ∧
      (∀ x∈es.flatMap Receipt.supply, E x=true ∧ 0<level T s x) ∧
      weight (radial T s) (es.flatMap Receipt.supply)+fee=
        (es.map fun e => raw e.layer e.pick).sum := by
  obtain ⟨es,g⟩ := replay_exists vs va run (List.Subset.refl _)
  obtain ⟨E,h,nd,stock⟩ := g.debit (offer_debit offer).2
  exact ⟨es,E,_,g,h,g.once.1,nd,stock,g.once.2⟩
#print axioms run_stock

end Scan
end P2775Temporal
