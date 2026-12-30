import FinalIntegrationEntry
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

inductive Slot where
  | boundary
  | row (k : Nat)
  | reserve
  | emit (k : Nat)
  | trim

-- k is the number of elements already constructed. A reallocation may
-- retain exactly the old initialized prefix while constructing its copy.
def simultaneous (v : Vec) := if v.size<v.cap then v.cap else v.cap+v.push.cap
def footprint (c : Phys.Caps) (b : Phys.Batch) : Slot → Nat
  | .boundary => 22*c.1+5*c.2
  | .row k => 22*simultaneous ((Vec.mk 0 c.1 0).batch k)+5*c.2
  | .reserve => 22*(buffers c b).1.cap+5*(c.2+max c.2 b.1)
  | .emit k => 22*(buffers c b).1.cap+
      5*simultaneous ((Vec.mk 0 (max c.2 b.1) 0).batch k)
  | .trim => 22*(buffers c b).1.cap+5*(buffers c b).2.cap

def occurs (b : Phys.Batch) : Slot → Prop
  | .row k => k<b.1
  | .emit k => k<b.2
  | _ => True

theorem simultaneous_le (v : Vec) : simultaneous v≤v.cap+v.push.cap := by
  unfold simultaneous
  split <;> omega
#print axioms simultaneous_le

theorem transient_cover (j : Job T W) (l r : List Phys.Batch) (b : Phys.Batch)
    (eq : batches j=l++b::r) (p : Slot) (hp : occurs b p) :
    ∃ s, Storage j s ∧ footprint (Phys.travel (0,0) l).1 b p≤s := by
  let c := (Phys.travel (0,0) l).1
  have cover (i k m v : Nat) (hi : i≤b.1) (hk : k≤b.1) (hm : m≤b.2) (hv : v≤b.2) :=
    Storage.during l r b eq i k m v hi hk hm hv
  have z : 0≤b.1 := Nat.zero_le _
  have y : 0≤b.2 := Nat.zero_le _
  cases p with
  | boundary => exact ⟨_,.boundary l (b::r) eq,Nat.le_refl _⟩
  | row k =>
    have h : k<b.1 := hp
    refine ⟨_,cover k (k+1) 0 0 (by omega) h y y,?_⟩
    have a := simultaneous_le ((Vec.mk 0 c.1 0).batch k)
    simp only [footprint,doubleSpace,Vec.batch,c] at *
    omega
  | reserve =>
    refine ⟨_,cover b.1 0 0 0 (Nat.le_refl _) z y y,?_⟩
    simp only [footprint,doubleSpace,buffers,Vec.batch]
    omega
  | emit k =>
    have h : k<b.2 := hp
    refine ⟨_,cover b.1 0 k (k+1) (Nat.le_refl _) z (by omega) h,?_⟩
    have a := simultaneous_le ((Vec.mk 0 (max c.2 b.1) 0).batch k)
    simp only [footprint,doubleSpace,buffers,Vec.batch,c] at *
    omega
  | trim =>
    refine ⟨_,cover b.1 0 b.2 0 (Nat.le_refl _) z (Nat.le_refl _) y,?_⟩
    simp only [footprint,doubleSpace,buffers,Vec.batch]
    omega
#print axioms transient_cover

inductive Site where
  | idle
  | fork
  | pair (x : Ticket) (r z : Pay)
  | front (d : StageData) (v : Part)

def here (j : Job T W) (a : ForwardTables) : Site → Prop
  | .idle | .fork => True
  | .pair x _ _ => x∈(attemptsM j a).flatMap issued
  | .front d v => d∈roundsUsed j ∧ v∈segments j a d

def localCells (j : Job T W) (a : ForwardTables) : Site → Nat
  | .idle => 0
  | .fork => forkSpace T.vertices.length
  | .pair x r z =>
    let q := observedGrid j x r z
    forkSpace T.vertices.length+gridSpace q.ready.length q.locked.length
  | .front _ v => locals T.vertices.length v

theorem local_cover (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (site : Site) (h : here j a site) : LocalSpace j (localCells j a site) := by
  cases site with
  | idle => exact .quiet
  | fork => exact .fork
  | pair x r z =>
    rw [here,(visits_eq j u).2.1] at h
    exact (pair_projection j u h (Nat.zero_le _) r z).2.1
  | front d v => exact ((pass_projection j u (some (0,0)) h.1).2.2.2.2 v h.2).2
#print axioms local_cover

def Peak (j : Job T W) (a : ForwardTables) :=
  let bs := (roundsUsed j).flatMap (sizes j a)
  let n := T.vertices.length
  ∀ site, here j a site →
    (∀ l r, bs=l++r → resident j+localCells j a site+
      (22*(Phys.travel (0,0) l).1.1+5*(Phys.travel (0,0) l).1.2)≤1572*(n*n)) ∧
    ∀ l b r, bs=l++b::r → ∀ p, occurs b p →
      resident j+localCells j a site+footprint (Phys.travel (0,0) l).1 b p≤1572*(n*n)

theorem peak (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    Peak j a := by
  unfold Peak
  intro bs n site hs
  have h := local_cover j u site hs
  have e : bs=batches j := by
    rw [← (rounds_eq j).2.1]
    apply congrArg List.flatten
    exact List.map_congr_left fun _ m => (pass_projection j u (some (0,0)) m).2.1
  refine ⟨fun l r eq => (live_peak j h (.boundary l r (e.symm.trans eq))).2,?_⟩
  intro l b r eq p hp
  obtain ⟨s,st,le⟩ := transient_cover j l r b (e.symm.trans eq) p hp
  exact Nat.le_trans (Nat.add_le_add_left le _) (live_peak j h st).2
#print axioms peak
end P2775Temporal.Scan.FinalIntegration
