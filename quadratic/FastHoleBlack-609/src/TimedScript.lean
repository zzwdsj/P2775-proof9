import TemporalSupply

namespace P2775Temporal
open P2775Staged P2775Matching P2775Trace

variable {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}

theorem fillEvents_append (a : Holes) (L R : List Event) :
    fillEvents a (L++R)=fillEvents (fillEvents a L) R := by
  induction L generalizing a with
  | nil => rfl
  | cons e L ih => exact ih (fill a e.pair)

theorem ordered_tail {e : Event} {L : List Event} (h : Ordered (e::L)) : Ordered L :=
  (List.pairwise_cons.mp h).2

theorem distinct_tail {e : Event} {L : List Event} (h : DistinctSources (e::L)) : DistinctSources L :=
  (List.nodup_cons.mp h).2

theorem ready_after_events (a : Holes) (L R : List Event)
    (ord : Ordered (L++R)) (nd : DistinctSources (L++R))
    (ready : SourceReady a (L++R)) (hne : ∀ e∈L++R, e.source≠e.target) :
    Ordered R ∧ DistinctSources R ∧ SourceReady (fillEvents a L) R := by
  induction L generalizing a with
  | nil => exact ⟨ord,nd,ready⟩
  | cons e L ih =>
    have hh := hne e (by simp)
    exact ih (fill a e.pair) (ordered_tail ord) (distinct_tail nd)
      (ready_tail a nd ready hh) (fun f hf=>hne f (by simp [hf]))

inductive Instr where
  | release (e : Event)
  | move (v : Nat) (epoch : Nat)

def events : List Instr→List Event
  | [] => []
  | .release e::L => e::events L
  | .move _ _::L => events L

def trajectory : List Instr→List Nat
  | [] => []
  | .release _::L => trajectory L
  | .move v _::L => v::trajectory L

def robotAt (r : Nat) : List Instr→Nat
  | [] => r
  | .release _::L => robotAt r L
  | .move v _::L => robotAt v L

def scriptCost (d : Nat→Nat→Nat) : List Instr→Nat
  | [] => 0
  | .release e::L => d e.source e.target+scriptCost d L
  | .move _ _::L => scriptCost d L

theorem events_append (L R : List Instr) : events (L++R)=events L++events R := by
  induction L with
  | nil => rfl
  | cons e L ih => cases e <;> simp [events,ih]

theorem trajectory_append (L R : List Instr) : trajectory (L++R)=trajectory L++trajectory R := by
  induction L with
  | nil => rfl
  | cons e L ih => cases e <;> simp [trajectory,ih]

theorem robotAt_append (r : Nat) (L R : List Instr) : robotAt r (L++R)=robotAt (robotAt r L) R := by
  induction L generalizing r with
  | nil => rfl
  | cons e L ih => cases e <;> simp [robotAt,ih]

def boardAt (a : Holes) (L : List Instr) := fillEvents a (events L)

theorem boardAt_append (a : Holes) (L R : List Instr) :
    boardAt a (L++R)=boardAt (boardAt a L) R := by
  simp [boardAt,events_append,fillEvents_append]

-- Every release must avoid the actual robot position in the script;
-- every individual robot movement is an original edge.
def ScriptGeometry (avoid : Nat→Nat→Nat→Prop) (adj : Nat→Nat→Prop)
    (r : Nat) (L : List Instr) : Prop :=
  (∀ p e q, L=p++(.release e::q) →
     e.source≠robotAt r p ∧ e.target≠robotAt r p ∧ avoid (robotAt r p) e.source e.target) ∧
  (∀ p v time q, L=p++(.move v time::q) → adj (robotAt r p) v)

-- Each robot destination is already supplied by then (initial supply
-- or an earlier recorded release), and its own release cannot have
-- been executed yet. This expresses the lifetime of required holes.
def ScriptCover (a : Holes) (L : List Instr) : Prop :=
  ∀ p v time q, L=p++(.move v time::q) →
    (a v=true ∨ ∃ e∈events p, e.target=v) ∧
    (∀ e∈events p, e.source≠v)

theorem prefix_free (a : Holes) (L : List Instr)
    (hne : ∀ e∈events L, e.source≠e.target)
    (cover : ScriptCover a L) {p v time q}
    (h : L=p++(.move v time::q)) : boardAt a p v=true := by
  have hh := cover p v time q h
  have sub : ∀ e∈events p, e∈events L := by
    intro e he
    rw [h,events_append]
    exact List.mem_append.mpr (.inl he)
  rcases hh.1 with hinit|ht
  · exact fillEvents_keep a _ hinit (fun e he=>Ne.symm (hh.2 e he))
  · exact filled_target_survives a _ (fun e he=>hne e (sub e he)) ht hh.2

-- Universal legality of the temporal script. This is a constructive
-- end-to-end execution in Trace, with no heuristic gap between
-- assignments and actual motion. All robot steps are preserved;
-- the obstacle cost is at most the sum of assigned distances.
theorem execute_script
    (r : Nat) (a : Holes) (L : List Instr)
    (free : a r=true)
    (ord : Ordered (events L)) (nd : DistinctSources (events L))
    (ready : SourceReady a (events L))
    (hne : ∀ e∈events L, e.source≠e.target)
    (geo : ScriptGeometry avoid adj r L)
    (cover : ScriptCover a L) :
    ∃ k, Trace d avoid adj k (trajectory L) ⟨r,a⟩
      ⟨robotAt r L,boardAt a L⟩ ∧ k≤scriptCost d L := by
  have aux : ∀ q p, L=p++q → boardAt a p (robotAt r p)=true →
      ∃ k, Trace d avoid adj k (trajectory q)
        ⟨robotAt r p,boardAt a p⟩ ⟨robotAt r L,boardAt a L⟩ ∧ k≤scriptCost d q := by
    intro q
    induction q with
    | nil =>
      intro p he hp
      have eq : L=p := by simpa using he
      rw [eq]
      exact ⟨0,.nil _,by simp [scriptCost]⟩
    | cons g q ih =>
      intro p he hp
      cases g with
      | release e =>
        have eMem : e∈events L := by rw [he,events_append]; simp [events]
        have hne' := hne e eMem
        have hg := geo.1 p e q he
        have hsplit : events L=events p++e::events q := by
          rw [he,events_append]; rfl
        have ord' : Ordered (events p++e::events q) := hsplit ▸ ord
        have nd' : DistinctSources (events p++e::events q) := hsplit ▸ nd
        have ready' : SourceReady a (events p++e::events q) := hsplit ▸ ready
        have allne : ∀ f∈events p++e::events q, f.source≠f.target := by
          intro f hf; exact hne f (hsplit.symm ▸ hf)
        rcases ready_after_events a (events p) (e::events q) ord' nd' ready' allne with ⟨ho,hn,hr⟩
        have hsrc : boardAt a p e.source=true := ready_head _ ho hr
        rcases fill_trace (d:=d) (adj:=adj) (robotAt r p) (boardAt a p) e.pair hne' hg.1 hg.2.1 hg.2.2 hsrc with ⟨c,hc,hcCost⟩
        have eq : L=(p++[.release e])++q := by simpa [List.append_assoc] using he
        have hrobot : robotAt r (p++[.release e])=robotAt r p := by rw [robotAt_append]; rfl
        have hboard : boardAt a (p++[.release e])=fill (boardAt a p) e.pair := by
          rw [boardAt_append]; rfl
        have hfree : boardAt a (p++[.release e]) (robotAt r (p++[.release e]))=true := by
          rw [hrobot,hboard]
          exact fill_keep _ _ (Ne.symm hg.1) hp
        rcases ih (p++[.release e]) eq hfree with ⟨k,hk,hcost⟩
        rw [hrobot,hboard] at hk
        have hh := hc.append hk
        exact ⟨c+k,hh,by simp only [scriptCost]; change c≤d e.source e.target at hcCost; omega⟩
      | move v time =>
        have hgoal := prefix_free a L hne cover he
        have hedge := geo.2 p v time q he
        have eq : L=(p++[.move v time])++q := by simpa [List.append_assoc] using he
        have hrobot : robotAt r (p++[.move v time])=v := by rw [robotAt_append]; rfl
        have hboard : boardAt a (p++[.move v time])=boardAt a p := by rw [boardAt_append]; rfl
        have hfree : boardAt a (p++[.move v time]) (robotAt r (p++[.move v time]))=true := by rw [hrobot,hboard]; exact hgoal
        rcases ih (p++[.move v time]) eq hfree with ⟨k,hk,hcost⟩
        rw [hrobot,hboard] at hk
        exact ⟨k,.robot hedge hp hgoal hk,hcost⟩
  exact aux L [] (by simp) free

#print axioms execute_script
end P2775Temporal
