import LabelMatching

namespace P2775Temporal
open P2775Tree P2775Staged P2775Actual P2775Local P2775Matching

variable {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}

-- One fixed index per original hole, with snapshots of all hole
-- positions at epoch boundaries. The complete labelling is actually
-- constructed from the consecutive real transport plans.
structure History (d : Nat→Nat→Nat) (n N : Nat) where
  pos : Nat→List Nat
  size : ∀ k, k≤n → (pos k).length=N
  nodup : ∀ k, k≤n → (pos k).Nodup
  stable : ∀ k i, k<n → i<N → (pos k).getD i 0∈pos (k+1) →
    (pos k).getD i 0=(pos (k+1)).getD i 0

def History.at {d : Nat→Nat→Nat} {n N} (H : History d n N) (k i : Nat) : Nat :=
  (H.pos k).getD i 0

theorem history_from_transports
    (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z≤d x y+d y z)
    (state : Nat→World) (obstacle robot : Nat→Nat) (n : Nat)
    (steps : ∀ k, k<n → Counted d avoid adj (obstacle k) (robot k) (state k) (state (k+1)))
    (xs : List Nat) (hn : xs.Nodup) (hx : holeSet xs=(state 0).holes) :
    ∃ H : History d n xs.length, H.pos 0=xs ∧
      (∀ k, k≤n → holeSet (H.pos k)=(state k).holes) ∧
      (∀ k, k<n → LabelCost d (H.pos k) (H.pos (k+1))≤obstacle k) := by
  induction n with
  | zero =>
    let H : History d 0 xs.length :=
      ⟨fun _=>xs,fun _ _=>rfl,fun _ _=>hn,by intro k i hk; omega⟩
    refine ⟨H,rfl,?_,?_⟩
    · intro k hk
      have eq : k=0 := by omega
      subst k
      exact hx
    · intro k hk; omega
  | succ n ih =>
    rcases ih (fun k hk=>steps k (by omega)) with ⟨H,h0,hh,hc⟩
    rcases labelled_transition diag tri (steps n (by omega)) (H.pos n)
      (H.nodup n (by omega)) (hh n (by omega)) with ⟨ys,hyn,hylen,hyset,hycost,hstable⟩
    let pos := fun k => if k=n+1 then ys else H.pos k
    have sz : ∀ k, k≤n+1 → (pos k).length=xs.length := by
      intro k hk
      by_cases he:k=n+1
      · simp [pos,he,hylen,H.size n (by omega)]
      · simp [pos,he,H.size k (by omega)]
    have nd : ∀ k, k≤n+1 → (pos k).Nodup := by
      intro k hk
      by_cases he:k=n+1
      · simp [pos,he,hyn]
      · simp [pos,he,H.nodup k (by omega)]
    have stable : ∀ k i, k<n+1 → i<xs.length → (pos k).getD i 0∈pos (k+1) →
        (pos k).getD i 0=(pos (k+1)).getD i 0 := by
      intro k i hk hi hm
      have he : k≠n+1 := by omega
      by_cases hkn : k=n
      · subst k
        simp [pos,he] at hm ⊢
        exact hstable i (by rw [H.size n (by omega)]; exact hi) hm
      · have he' : k+1≠n+1 := by omega
        simp [pos,he,he'] at hm ⊢
        exact H.stable k i (by omega) hi hm
    let H' : History d (n+1) xs.length := ⟨pos,sz,nd,stable⟩
    refine ⟨H',?_,?_,?_⟩
    · simp [H',pos,h0]
    · intro k hk
      by_cases he : k=n+1
      · simp [H',pos,he,hyset]
      · simp [H',pos,he,hh k (by omega)]
    · intro k hk
      have he : k≠n+1 := by omega
      by_cases hkn : k=n
      · subst k
        simpa [H',pos,he] using hycost
      · have he' : k+1≠n+1 := by omega
        simpa [H',pos,he,he'] using hc k (by omega)

-- A task lifetime: first and last snapshot at which its vertex is
-- required empty. If present throughout a lifetime, the assigned label
-- never changes over that interval, by fixed common-hole matchings.
structure TaskWindow where
  vertex : Nat
  first : Nat
  last : Nat
  duration : first≤last

def Active {d : Nat→Nat→Nat} {n N} (H : History d n N) (t : TaskWindow) : Prop :=
  t.last≤n ∧ ∀ k, t.first≤k → k≤t.last → t.vertex∈H.pos k

theorem fixed_through_window {d : Nat→Nat→Nat} {n N} (H : History d n N)
    (t : TaskWindow) (active : Active H t) {i : Nat} (hi : i<N)
    (first : H.at t.first i=t.vertex) :
    ∀ k, t.first≤k → k≤t.last → H.at k i=t.vertex := by
  have aux : ∀ m, t.first+m≤t.last → H.at (t.first+m) i=t.vertex := by
    intro m
    induction m with
    | zero => intro _; simpa using first
    | succ m ih =>
      intro hm
      have hprev : H.at (t.first+m) i=t.vertex := ih (by omega)
      have hmem := active.2 (t.first+m+1) (by omega) (by omega)
      have heq := H.stable (t.first+m) i (by have := active.1; omega) hi
        (by change H.at (t.first+m) i∈H.pos (t.first+m+1); rw [hprev]; exact hmem)
      simpa [History.at,Nat.add_assoc] using heq.symm.trans hprev
  intro k hlo hhi
  have eq : t.first+(k-t.first)=k := by omega
  simpa [eq] using aux (k-t.first) (by omega)

theorem assigned_label_exists {d : Nat→Nat→Nat} {n N} (H : History d n N)
    (t : TaskWindow) (active : Active H t) :
    ∃ i, i<N ∧ H.at t.first i=t.vertex := by
  have h := active.2 t.first (by omega) t.duration
  rcases List.getElem_of_mem h with ⟨i,hi,he⟩
  have hs := H.size t.first (by have := active.1; have := t.duration; omega)
  refine ⟨i,by omega,?_⟩
  unfold History.at List.getD
  rw [List.getElem?_eq_getElem hi]
  simp [he]

-- A single labelled hole cannot supply two different active tasks
-- whose lifetime intervals overlap. In particular the first task
-- MUST have expired before the second can reuse the hole.
theorem same_label_separated {d : Nat→Nat→Nat} {n N} (H : History d n N)
    (p q : TaskWindow) (ap : Active H p) (aq : Active H q)
    (hne : p.vertex≠q.vertex) {i : Nat} (hi : i<N)
    (hp : H.at p.first i=p.vertex) (hq : H.at q.first i=q.vertex)
    (order : p.first≤q.first) : p.last<q.first := by
  by_cases h : q.first≤p.last
  · have hh := fixed_through_window H p ap hi hp q.first order h
    exact False.elim (hne (hh.symm.trans hq))
  · omega

#print axioms history_from_transports
#print axioms fixed_through_window
#print axioms same_label_separated
end P2775Temporal
