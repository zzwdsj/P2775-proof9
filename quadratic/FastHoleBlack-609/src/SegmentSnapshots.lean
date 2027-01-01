import SupplyIntegration
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Trace P2775Global

-- A specified robot trace cut into simple journeys. The destinations
-- list of each journey excludes its starting vertex.
inductive SimpleSegments (T : CutTree) : Nat→List (List Nat)→Nat→Prop where
  | nil (r) : SimpleSegments T r [] r
  | cons {r u t l L} : Walk T.edge r l u → (r::l).Nodup →
      SimpleSegments T u L t → SimpleSegments T r (l::L) t

-- A normalized sequence consists of stationary obstacle moves followed
-- by a fully vacant straight journey, followed by the next stage.
-- All primitive costs and the exact final board are retained.
inductive NormalizedSegments (T : CutTree) : List (List Nat)→Nat→World→World→Prop where
  | nil {o s t} : Primitive T o [] s t → NormalizedSegments T [] o s t
  | cons {l L o p s t r u a} :
      Primitive T o [] s ⟨r,a⟩ →
      Walk T.edge r l u → (∀ x∈r::l, a x=true) →
      NormalizedSegments T L p ⟨u,a⟩ t →
      NormalizedSegments T (l::L) (o+p) s t

theorem normalized_segments_real {T : CutTree} {L o s t}
    (h : NormalizedSegments T L o s t) :
    Primitive T o L.flatten s t := by
  induction h with
  | nil h => exact h
  | @cons l L o p s t r u a pre walk free tail ih =>
    have hp : Primitive T 0 l ⟨r,a⟩ ⟨u,a⟩ := walk.run a free
    simpa using (pre.append hp).append ih

theorem normalize_all_segments {T : CutTree} {L r t}
    (segs : SimpleSegments T r L t) :
    ∀ {o s w}, Primitive T o L.flatten s w → s.robot=r → w.robot=t →
      T.valid r → ValidHoles T s.holes → s.holes s.robot=true →
      NormalizedSegments T L o s w := by
  induction segs with
  | nil r =>
    intro o s w h _ _ _ _ _
    exact .nil h
  | @cons r u t l L walk nd tail ih =>
    intro o s w h hs hw hr hvalid hfree
    have h' : Primitive T o (l++L.flatten) s w := h
    rcases h'.split with ⟨mid,i,j,hsum,hfirst,hrest⟩
    have hlast := trace_last hfirst
    rw [hs,walk_last walk] at hlast
    have hmid : mid.robot=u := (Option.some.inj hlast).symm
    have hnd : (s.robot::l).Nodup := by rw [hs]; exact nd
    rcases straight_primitive hfirst (hs.symm ▸ hr) hfree hnd with ⟨a,b,E,hab,hpre,hmove,hpost,hE⟩
    rw [hs] at hpre hmove hE
    rw [hmid] at hmove hpost
    have htail : Primitive T (b+j) L.flatten ⟨u,E⟩ w := hpost.append hrest
    have hEvalid := (primitive_valid_final hpre (hs.symm ▸ hr) hvalid).2
    have huvalid := Walk.valid_vertices walk hr u walk.end_mem
    have hnorm := ih htail rfl hw huvalid hEvalid (hE u walk.end_mem)
    have all := NormalizedSegments.cons hpre walk hE hnorm
    have eq : a+(b+j)=o := by omega
    rw [eq] at all
    exact all

#print axioms normalize_all_segments

structure Snapshots (T : CutTree) (L : List (List Nat)) (s : World) (o : Nat) where
  state : Nat→World
  obstacle : Nat→Nat
  robot : Nat→Nat
  start : state 0=s
  first : L≠[] → Primitive T (obstacle 0) [] (state 0) (state 1)
  trans : ∀ k, k<L.length →
    P2775Actual.Counted T.distance T.avoid T.edge (obstacle k) (robot k) (state k) (state (k+1))
  covered : ∀ k, k<L.length →
    ∀ x∈(state (k+1)).robot::L.getD k [], (state (k+1)).holes x=true
  startAt : ∀ k, k<L.length → (s.robot::(L.take k).flatten).getLast?=some (state (k+1)).robot
  costBound : sumN L.length obstacle≤o

-- Extract the entire chain of elementary transport snapshots from
-- the concrete multi-segment normal form. No cost is charged for a
-- pure robot traversal. Trailing obstacle movements are discarded
-- only in this cost lower-bound calculation (not from the old plan).
theorem snapshots_of_normalized {T : CutTree} {L o s t}
    (h : NormalizedSegments T L o s t) (hr : T.valid s.robot) :
    Nonempty (Snapshots T L s o) := by
  induction h with
  | @nil o s t h =>
    refine ⟨⟨fun _=>s,fun _=>0,fun _=>0,rfl,?_,?_,?_,?_,?_⟩⟩
    · intro hn; contradiction
    · intro k hk; simp at hk
    · intro k hk; simp at hk
    · intro k hk; simp at hk
    · simp [sumN]
  | @cons l L o p s t r u a pre walk free tail ih =>
    have hlast := trace_last pre
    have eqr : s.robot=r := by simpa using hlast
    have hrv : T.valid r := eqr ▸ hr
    have huv := Walk.valid_vertices walk hrv u walk.end_mem
    rcases ih huv with ⟨H⟩
    let state := fun k : Nat => match k with
      | 0 => s
      | 1 => ⟨r,a⟩
      | j+2 => H.state (j+1)
    let obs := fun k : Nat => match k with
      | 0 => o
      | j+1 => H.obstacle j
    let robot := fun k : Nat => match k with
      | 0 => 0
      | 1 => l.length
      | j+2 => H.robot (j+1)
    refine ⟨⟨state,obs,robot,rfl,fun _=>pre,?_,?_,?_,?_⟩⟩
    · intro k hk
      cases k with
      | zero => exact (primitive_as_macro pre hr).counted
      | succ k =>
        cases k with
        | zero =>
          have hne : L≠[] := by intro eq; simp [eq] at hk
          have h1 := H.first hne
          rw [H.start] at h1
          have journey : Primitive T 0 l ⟨r,a⟩ ⟨u,a⟩ := walk.run a free
          have joined := journey.append h1
          have htrans := (primitive_as_macro joined hrv).counted
          simpa [state,obs,robot] using htrans
        | succ k =>
          have ht := H.trans (k+1) (by simp at hk; omega)
          exact ht
    · intro k hk x hx
      cases k with
      | zero => exact free x hx
      | succ k =>
        exact H.covered k (by simp at hk;omega) x hx
    · intro k hk
      cases k with
      | zero => simpa [state] using eqr
      | succ k =>
        have h := H.startAt k (by simp at hk; omega)
        change (u::(L.take k).flatten).getLast?=some (H.state (k+1)).robot at h
        change (s.robot::((l::L).take (k+1)).flatten).getLast?=some (H.state (k+1)).robot
        rw [eqr,List.take_succ_cons,List.flatten_cons]
        change ((r::l)++(L.take k).flatten).getLast?=some (H.state (k+1)).robot
        rw [List.getLast?_append,walk_last walk]
        change ([u]++(L.take k).flatten).getLast?=some (H.state (k+1)).robot at h
        rw [List.getLast?_append,List.getLast?_singleton] at h
        exact h
    · simp only [List.length_cons,sumN_shift]
      have eq : sumN L.length (fun i=>obs (i+1))=sumN L.length H.obstacle := by
        apply sumN_congr; intro i hi; rfl
      rw [eq]
      have hh := H.costBound
      change o+sumN L.length H.obstacle≤o+p
      omega

#print axioms snapshots_of_normalized
end P2775Temporal
