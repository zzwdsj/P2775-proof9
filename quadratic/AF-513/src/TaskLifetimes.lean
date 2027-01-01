import TimedScript

namespace P2775Temporal
open P2775Staged P2775Trace P2775Matching

variable {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}

-- At each epoch all releases are done before the robot starts the
-- ensuing straight segment. This key gives a precise total ordering
-- of action TYPES, without ordering the releases among themselves.
def Instr.key : Instr→Nat
  | .release e => 2*e.epoch
  | .move _ k => 2*k+1

def Timed (L : List Instr) : Prop := L.Pairwise (fun a b=>a.key≤b.key)

theorem event_mem_instr {e : Event} {L : List Instr} (h : e∈events L) :
    .release e ∈ L := by
  induction L with
  | nil => contradiction
  | cons g L ih =>
    cases g with
    | release f =>
      rcases List.mem_cons.mp h with rfl|ht
      · exact List.mem_cons.mpr (.inl rfl)
      · exact List.mem_cons.mpr (.inr (ih ht))
    | move v k => exact List.mem_cons.mpr (.inr (ih h))

theorem instr_mem_event {e : Event} {L : List Instr} (h : .release e∈L) :
    e∈events L := by
  induction L with
  | nil => contradiction
  | cons f L ih =>
    cases f with
    | release g =>
      rcases List.mem_cons.mp h with h|h
      · cases h; exact List.mem_cons.mpr (.inl rfl)
      · exact List.mem_cons.mpr (.inr (ih h))
    | move v k =>
      rcases List.mem_cons.mp h with h|h
      · contradiction
      · exact ih h

theorem timed_ordered {L : List Instr} (h : Timed L) : Ordered (events L) := by
  induction L with
  | nil => exact .nil
  | cons f L ih =>
    have hs := List.pairwise_cons.mp h
    cases f with
    | release e =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih hs.2⟩
      intro z hz
      have hh := hs.1 (.release z) (event_mem_instr hz)
      change 2*e.epoch≤2*z.epoch at hh
      omega
    | move v k => exact ih hs.2

-- Every task vertex has a first and a last epoch in which it must
-- remain vacant. A park center and its parking neighbour stay active
-- for two adjacent epochs; other tasks are active for one epoch.
structure LifetimeData where
  task : Nat→Prop
  rear : Nat→Prop
  first : Nat→Nat
  last : Nat→Nat

structure LifetimeAssignment (D : LifetimeData) (a : Holes) (L : List Instr) : Prop where
  duration : ∀ x, D.task x → D.first x≤D.last x
  disjoint : ∀ x, D.rear x → ¬D.task x
  rearReady : ∀ x, D.rear x → a x=true
  assigned : ∀ x, D.task x → a x=true ∨
      ∃ e∈events L, e.target=x ∧ e.epoch≤D.first x
  sources : ∀ e∈events L, D.rear e.source ∨ D.task e.source
  afterService : ∀ e∈events L, D.task e.source → D.last e.source<e.epoch
  targets : ∀ e∈events L, D.task e.target
  moves : ∀ v k, .move v k∈L → D.task v ∧ D.first v≤k ∧ k≤D.last v

theorem assigned_ready {D : LifetimeData} {a : Holes} {L : List Instr}
    (h : LifetimeAssignment D a L) : SourceReady a (events L) := by
  intro e he
  rcases h.sources e he with hr|ht
  · exact .inl (h.rearReady _ hr)
  · rcases h.assigned _ ht with hfree|⟨f,hf,htarget,hepoch⟩
    · exact .inl hfree
    · have h1 := h.duration _ ht
      have h2 := h.afterService e he ht
      exact .inr ⟨f,hf,htarget,by omega⟩

theorem assigned_nontrivial {D : LifetimeData} {a : Holes} {L : List Instr}
    (h : LifetimeAssignment D a L)
    (deadline : ∀ e∈events L, e.epoch≤D.first e.target) :
    ∀ e∈events L, e.source≠e.target := by
  intro e he eq
  have ht := h.targets e he
  have hr : D.task e.source := eq.symm ▸ ht
  have h1 := h.afterService e he hr
  have h2 := h.duration _ hr
  have h3 := deadline e he
  rw [←eq] at h3
  omega

theorem assigned_cover {D : LifetimeData} {a : Holes} {L : List Instr}
    (timed : Timed L) (h : LifetimeAssignment D a L) : ScriptCover a L := by
  intro p v k q he
  have hmove : .move v k∈L := by rw [he]; simp
  rcases h.moves v k hmove with ⟨task,hfirst,hlast⟩
  have timed' : Timed (p++(.move v k::q)) := he ▸ timed
  have hpt := List.pairwise_append.mp timed'
  have afterMove := (List.pairwise_cons.mp hpt.2.1).1
  constructor
  · rcases h.assigned v task with hfree|⟨e,hevent,hetarget,hepoch⟩
    · exact .inl hfree
    · have hmem := event_mem_instr hevent
      rw [he] at hmem
      rcases List.mem_append.mp hmem with hp|hq
      · exact .inr ⟨e,instr_mem_event hp,hetarget⟩
      · rcases List.mem_cons.mp hq with impossible|hq
        · contradiction
        · have hh := afterMove (.release e) hq
          change 2*k+1≤2*e.epoch at hh
          omega
  · intro e hevent eq
    have hm := event_mem_instr hevent
    have heFull := instr_mem_event (he.symm ▸ List.mem_append.mpr (.inl hm))
    have hL : D.task e.source := eq.symm ▸ task
    have hh := h.afterService e heFull hL
    have htime := hpt.2.2 (.release e) hm (.move v k) (by simp)
    change 2*e.epoch≤2*k+1 at htime
    rw [eq] at hh
    omega

-- The time-order constraints alone supply the previously explicit
-- cover and source-readiness premises. Geometry remains a separate
-- theorem about the actual tree parking positions.
theorem realize_lifetime_assignment
    (r : Nat) (a : Holes) (L : List Instr) (D : LifetimeData)
    (free : a r=true)
    (timed : Timed L) (nd : DistinctSources (events L))
    (h : LifetimeAssignment D a L)
    (deadline : ∀ e∈events L, e.epoch≤D.first e.target)
    (geo : ScriptGeometry avoid adj r L) :
    ∃ k, Trace d avoid adj k (trajectory L) ⟨r,a⟩
      ⟨robotAt r L,boardAt a L⟩ ∧ k≤scriptCost d L :=
  execute_script r a L free (timed_ordered timed) nd (assigned_ready h)
    (assigned_nontrivial h deadline) geo (assigned_cover timed h)

#print axioms realize_lifetime_assignment
end P2775Temporal
