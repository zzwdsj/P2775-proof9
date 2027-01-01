import InitialLabels
namespace P2775Temporal
open P2775Staged P2775Trace P2775Matching P2775Tree

-- Complete sufficiency of the assignment once its finite timed script
-- has been generated (parking positions and chronological event order
-- are explicit). No assumptions are made about unassigned holes, or
-- whether assigned destinations initially happen to be vacant.
theorem realize_initial_then_releases
    {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}
    (diag : ∀ x, d x x=0) (tri : ∀ x y z, d x z≤d x y+d y z)
    (r : Nat) (a : Holes) (p : PairList Nat) (L : List Instr) (D : LifetimeData)
    (eligible : Nat→Prop)
    (free : a r=true) (hs : (src p).Nodup) (ht : (dst p).Nodup)
    (ready : ∀ x∈src p, a x=true)
    (sElig : ∀ x∈src p, eligible x) (tElig : ∀ x∈dst p, eligible x)
    (safe : ∀ x y, eligible x → eligible y → x≠r ∧ y≠r ∧ avoid r x y)
    (duration : ∀ x, D.task x → D.first x≤D.last x)
    (disjoint : ∀ x, D.rear x → ¬D.task x)
    (rear : ∀ x, D.rear x → a x=true ∧ x∉src p)
    (assigned : ∀ x, D.task x → x∈dst p ∨
      ∃ e∈events L, e.target=x ∧ e.epoch≤D.first x)
    (sources : ∀ e∈events L, D.rear e.source ∨ D.task e.source)
    (afterService : ∀ e∈events L, D.task e.source → D.last e.source<e.epoch)
    (targets : ∀ e∈events L, D.task e.target)
    (moves : ∀ v k, .move v k∈L → D.task v ∧ D.first v≤k ∧ k≤D.last v)
    (deadline : ∀ e∈events L, e.epoch≤D.first e.target)
    (timed : Timed L) (nd : DistinctSources (events L))
    (geo : ScriptGeometry avoid adj r L) :
    ∃ b k, Trace d avoid adj k (trajectory L) ⟨r,a⟩
      ⟨robotAt r L,b⟩ ∧ k≤cost d p+scriptCost d L := by
  rcases initial_supply (adj:=adj) diag tri r eligible a p hs ht ready sElig tElig safe with
    ⟨b,c,hpre,hc,hTargets,hKeep⟩
  have hr : r∉src p := by
    intro hh
    have he := sElig r hh
    exact (safe r r he he).1 rfl
  have assign : LifetimeAssignment D b L := by
    refine ⟨duration,disjoint,?_,?_,sources,afterService,targets,moves⟩
    · intro x hx
      exact hKeep x (rear x hx).1 (rear x hx).2
    · intro x hx
      rcases assigned x hx with h|h
      · exact .inl (hTargets x h)
      · exact .inr h
  rcases realize_lifetime_assignment (d:=d) r b L D (hKeep r free hr)
    timed nd assign deadline geo with ⟨c',hrest,hCost⟩
  exact ⟨_,c+c',by simpa using hpre.append hrest,by omega⟩

-- Actual tree positive-layer initial matching and straddling release
-- safety discharge the geometry premises. The script's release
-- positions must occur at the specified parking neighbour.
theorem parking_script_geometry {T path n} (sp : Spine T path n)
    (L : List Instr)
    (moves : ∀ p v k q, L=p++(.move v k::q) → T.edge (robotAt (path 0) p) v)
    (parks : ∀ p e q, L=p++(.release e::q) →
      ∃ r z, Parking T path n r z ∧ robotAt (path 0) p=z ∧
        project T.cuts (path 0) (path n) e.source<r ∧
        r<project T.cuts (path 0) (path n) e.target) :
    ScriptGeometry T.avoid T.edge (path 0) L := by
  refine ⟨?_,moves⟩
  intro p e q he
  rcases parks p e q he with ⟨r,z,hpark,hz,hs,ht⟩
  have hAvoid := straddling_park_avoids sp hpark hs ht
  have hne := endpoint_avoid hAvoid
  rw [hz]
  exact ⟨hne.1,hne.2,hAvoid⟩

-- The ordinary geometric release constraints imply the entire
-- abstract lifetime assignment arithmetic. Layer zero sources are
-- only original rear holes, while positive-layer sources are tasks.
def spineLifetimes (S : List Side) (s t : Nat) (parks : List Nat)
    (task rear : Nat→Prop) : LifetimeData :=
  ⟨task,rear,fun x=>firstEpoch parks (project S s t x),
    fun x=>lastEpoch parks (project S s t x)⟩

theorem release_epoch_constraints (S : List Side) (s t : Nat) (P : List Nat)
    (e : Event)
    (when : e.epoch=lastEpoch P (project S s t e.source)+1)
    (intervening : ∃ r∈P, project S s t e.source<r ∧ r<project S s t e.target) :
    lastEpoch P (project S s t e.source)<e.epoch ∧ e.epoch≤firstEpoch P (project S s t e.target) := by
  rcases intervening with ⟨r,hr,hi,hj⟩
  rw [when]
  exact first_release_deadline P hr hi hj

#print axioms realize_initial_then_releases
#print axioms parking_script_geometry
#print axioms release_epoch_constraints
end P2775Temporal
