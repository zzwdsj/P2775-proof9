import DegreeTwo

namespace P2775Temporal
open P2775Staged P2775Matching P2775Trace P2775Local

variable {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}

-- An assigned supply need not actually be moved when the destination
-- is vacant already. This is a sound operation, not an assumption
-- that the destination is occupied.
def fill (a : Holes) (p : Pair) : Holes :=
  if a p.2 then a else shift a p

theorem fill_target (a : Holes) (p : Pair) (hne : p.1≠p.2) :
    fill a p p.2=true := by
  cases h:a p.2 <;> simp [fill,h,shift,Ne.symm hne]

theorem fill_keep (a : Holes) (p : Pair) {x : Nat}
    (hn : x≠p.1) (hx : a x=true) : fill a p x=true := by
  cases h:a p.2 <;> simp [fill,h,shift,hn,hx]

theorem fill_unchanged (a : Holes) (p : Pair) {x : Nat}
    (h1 : x≠p.1) (h2 : x≠p.2) : fill a p x=a x := by
  cases h:a p.2 <;> simp [fill,h,shift,h1,h2]

theorem fill_trace (r : Nat) (a : Holes) (p : Pair)
    (hne : p.1≠p.2) (h1 : p.1≠r) (h2 : p.2≠r)
    (hav : avoid r p.1 p.2) (hsrc : a p.1=true) :
    ∃ k, Trace d avoid adj k [] ⟨r,a⟩ ⟨r,fill a p⟩ ∧ k≤d p.1 p.2 := by
  cases h:a p.2 with
  | true => refine ⟨0,?_,by omega⟩; simpa [fill,h] using (Trace.nil (d:=d) (avoid:=avoid) (adj:=adj) ⟨r,a⟩)
  | false =>
    refine ⟨d p.1 p.2,?_,by omega⟩
    simpa [fill,h] using (Trace.exchange (d:=d) (adj:=adj) hne h1 h2 hsrc h hav
      (Trace.nil (d:=d) (avoid:=avoid) (adj:=adj) ⟨r,shift a p⟩))

def fillPairs (a : Holes) : PairList Nat → Holes
  | [] => a
  | e::p => fillPairs (fill a e) p

theorem fillPairs_keep (a : Holes) (p : PairList Nat) {x : Nat}
    (hn : x∉src p) (hx : a x=true) : fillPairs a p x=true := by
  induction p generalizing a with
  | nil => exact hx
  | cons e p ih =>
    have hh : x≠e.1 := fun he=>hn (List.mem_cons.mpr (.inl he))
    have ht : x∉src p := fun h=>hn (List.mem_cons.mpr (.inr h))
    exact ih (fill a e) ht (fill_keep _ _ hh hx)

theorem fillPairs_targets (a : Holes) (p : PairList Nat) (well : Well p) :
    ∀ x∈dst p, fillPairs a p x=true := by
  induction p generalizing a with
  | nil => simp [dst]
  | cons e p ih =>
    intro x hx
    rcases List.mem_cons.mp (show x∈e.2::dst p from hx) with he|he
    · subst x
      exact fillPairs_keep (fill a e) p well.head.2.2.2.1 (fill_target a e well.head.1)
    · exact ih (fill a e) well.tail x he

theorem fillPairs_trace (r : Nat) (a : Holes) (p : PairList Nat)
    (well : Well p) (safe : Safe r p avoid) (ready : ∀ x∈src p, a x=true) :
    ∃ k, Trace d avoid adj k [] ⟨r,a⟩ ⟨r,fillPairs a p⟩ ∧ k≤cost d p := by
  induction p generalizing a with
  | nil => exact ⟨0,.nil _,by simp [cost]⟩
  | cons e p ih =>
    have he := safe e (by simp)
    have hsrc := ready e.1 (by simp [src])
    rcases fill_trace (d:=d) (adj:=adj) r a e well.head.1 he.1 he.2.1 he.2.2 hsrc with
       ⟨c,hstep,hc⟩
    have nr : ∀ x∈src p, fill a e x=true := by
      intro x hx
      have ne : x≠e.1 := fun eq=>well.head.2.1 (eq ▸ hx)
      exact fill_keep _ _ ne (ready x (List.mem_cons.mpr (.inr hx)))
    rcases ih (fill a e) well.tail (fun x hx=>safe x (by simp [hx])) nr with
      ⟨k,hk,hcost⟩
    have hh := hstep.append hk
    rcases e with ⟨x,y⟩
    change c≤d x y at hc
    exact ⟨c+k,hh,by simp [cost]; omega⟩

-- Initial assignments can form chains or cycles; fixing common
-- endpoints first eliminates them algebraically. Only selected
-- original holes may be removed; all targets are vacant afterwards.
theorem initial_supply
    (diag : ∀ x, d x x=0) (triangle : ∀ x y z, d x z≤d x y+d y z)
    (r : Nat) (eligible : Nat→Prop) (a : Holes) (p : PairList Nat)
    (hs : (src p).Nodup) (ht : (dst p).Nodup)
    (ready : ∀ x∈src p, a x=true)
    (sElig : ∀ x∈src p, eligible x) (tElig : ∀ x∈dst p, eligible x)
    (safe : ∀ x y, eligible x → eligible y → x≠r ∧ y≠r ∧ avoid r x y) :
    ∃ b k, Trace d avoid adj k [] ⟨r,a⟩ ⟨r,b⟩ ∧ k≤cost d p ∧
      (∀ x∈dst p, b x=true) ∧
      (∀ x, a x=true → x∉src p → b x=true) := by
  rcases prune_common d diag triangle p hs ht with ⟨q,hq1,hq2,hqs,hqt,hqc⟩
  have well : Well q := by
    refine ⟨hq1,hq2,?_⟩
    intro x hx hy
    exact ((hqs x).mp hx).2 ((hqt x).mp hy).1
  have hready : ∀ x∈src q, a x=true := fun x hx=>ready x ((hqs x).mp hx).1
  have hsafe : Safe r q avoid := by
    intro e he
    have h1 := ((hqs e.1).mp (List.mem_map.mpr ⟨e,he,rfl⟩)).1
    have h2 := ((hqt e.2).mp (List.mem_map.mpr ⟨e,he,rfl⟩)).1
    exact safe _ _ (sElig _ h1) (tElig _ h2)
  rcases fillPairs_trace (d:=d) (adj:=adj) r a q well hsafe hready with ⟨k,hk,hcost⟩
  refine ⟨fillPairs a q,k,hk,by omega,?_,?_⟩
  · intro x hx
    by_cases hsx : x∈src p
    · exact fillPairs_keep a q (fun h=>((hqs x).mp h).2 hx) (ready x hsx)
    · exact fillPairs_targets a q well x ((hqt x).mpr ⟨hx,hsx⟩)
  · intro x hx hns
    exact fillPairs_keep a q (fun h=>hns ((hqs x).mp h).1) hx

-- A release event executes at a parking epoch; all events use a unique
-- source. A predecessor that supplies this source must have executed
-- at a STRICTLY earlier epoch. Same-epoch dependency is not allowed.
structure Event where
  source : Nat
  target : Nat
  epoch : Nat

def Event.pair (e : Event) : Pair := (e.source,e.target)

def Ordered (L : List Event) : Prop :=
  L.Pairwise (fun e f=>e.epoch≤f.epoch)

def SourceReady (a : Holes) (L : List Event) : Prop :=
  ∀ e∈L, a e.source=true ∨
    ∃ f∈L, f.target=e.source ∧ f.epoch<e.epoch

def DistinctSources (L : List Event) : Prop := (L.map Event.source).Nodup

def fillEvents (a : Holes) : List Event → Holes
  | [] => a
  | e::L => fillEvents (fill a e.pair) L

theorem ready_head (a : Holes) {e : Event} {L : List Event}
    (ord : Ordered (e::L)) (ready : SourceReady a (e::L)) :
    a e.source=true := by
  rcases ready e (by simp) with h|⟨f,hf,ht,hl⟩
  · exact h
  · rcases List.mem_cons.mp hf with rfl|hf
    · omega
    · have hh := (List.pairwise_cons.mp ord).1 f hf; omega

theorem ready_tail (a : Holes) {e : Event} {L : List Event}
    (nd : DistinctSources (e::L)) (ready : SourceReady a (e::L))
    (hne : e.source≠e.target) : SourceReady (fill a e.pair) L := by
  intro g hg
  have hnd := List.nodup_cons.mp nd
  have neq : g.source≠e.source := fun h=>hnd.1 (h ▸ List.mem_map.mpr ⟨g,hg,rfl⟩)
  rcases ready g (by simp [hg]) with hg'|⟨f,hf,ht,hl⟩
  · exact .inl (fill_keep _ _ neq hg')
  · rcases List.mem_cons.mp hf with rfl|hf
    · exact .inl (ht ▸ fill_target a f.pair hne)
    · exact .inr ⟨f,hf,ht,hl⟩

theorem fillEvents_keep (a : Holes) (L : List Event) {x : Nat}
    (hx : a x=true) (hn : ∀ e∈L, x≠e.source) :
    fillEvents a L x=true := by
  induction L generalizing a with
  | nil => exact hx
  | cons e L ih =>
    exact ih (fill a e.pair) (fill_keep _ _ (hn e (by simp)) hx) (fun f hf=>hn f (by simp [hf]))

-- At a stage cut, any target supplied in the processed events remains
-- vacant unless it has been explicitly consumed as a release source.
theorem filled_target_survives (a : Holes) (L : List Event)
    (hne : ∀ e∈L, e.source≠e.target)
    {x : Nat} (ht : ∃ e∈L, e.target=x)
    (hn : ∀ e∈L, e.source≠x) :
    fillEvents a L x=true := by
  induction L generalizing a with
  | nil => rcases ht with ⟨e,he,_⟩; contradiction
  | cons e L ih =>
    rcases ht with ⟨f,hf,heq⟩
    rcases List.mem_cons.mp hf with rfl|hf
    · exact fillEvents_keep (fill a f.pair) L
        (heq ▸ fill_target a f.pair (hne f (by simp)))
        (fun g hg => Ne.symm (hn g (by simp [hg])))
    · exact ih (fill a e.pair) (fun e he=>hne e (by simp [he]))
        ⟨f,hf,heq⟩ (fun e he=>hn e (by simp [he]))

#print axioms initial_supply
#print axioms ready_head
#print axioms ready_tail
#print axioms filled_target_survives
end P2775Temporal
