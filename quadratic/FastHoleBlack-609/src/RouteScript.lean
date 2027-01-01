import FrameFacts
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Matching

def releaseBlock (E : List Event) : List Instr := E.map Instr.release
def moveBlock (l : List Nat) (k : Nat) : List Instr := l.map (fun x=>Instr.move x k)

inductive ScriptWalk (avoid : Nat→Nat→Nat→Prop) (adj : Nat→Nat→Prop) :
    Nat→List Instr→Nat→Prop where
  | nil (r) : ScriptWalk avoid adj r [] r
  | release {r t e L} : e.source≠r → e.target≠r → avoid r e.source e.target →
      ScriptWalk avoid adj r L t → ScriptWalk avoid adj r (.release e::L) t
  | move {r v t k L} : adj r v → ScriptWalk avoid adj v L t →
      ScriptWalk avoid adj r (.move v k::L) t

theorem scriptWalk_append {avoid adj r u t L R}
    (h : ScriptWalk avoid adj r L u) (j : ScriptWalk avoid adj u R t) :
    ScriptWalk avoid adj r (L++R) t := by
  induction h with
  | nil r => exact j
  | release h1 h2 h3 tail ih => exact .release h1 h2 h3 (ih j)
  | move hedge tail ih => exact .move hedge (ih j)

theorem scriptWalk_geometry {avoid adj r t L} (h : ScriptWalk avoid adj r L t) :
    ScriptGeometry avoid adj r L := by
  induction h with
  | nil r =>
    constructor
    · intro p e q he; have hh:=congrArg List.length he; simp at hh; omega
    · intro p v k q he; have hh:=congrArg List.length he; simp at hh; omega
  | @release r t e L h1 h2 h3 tail ih =>
    constructor
    · intro p f q he
      cases p with
      | nil =>
        have hh : Instr.release e=Instr.release f := (List.cons.inj he).1
        cases hh; exact ⟨h1,h2,h3⟩
      | cons g p =>
        rcases List.cons.inj he with ⟨rfl,hh⟩
        exact ih.1 p f q hh
    · intro p v k q he
      cases p with
      | nil => have hh := (List.cons.inj he).1; contradiction
      | cons g p =>
        rcases List.cons.inj he with ⟨rfl,hh⟩
        exact ih.2 p v k q hh
  | @move r v t k L hedge tail ih =>
    constructor
    · intro p f q he
      cases p with
      | nil => have hh := (List.cons.inj he).1; contradiction
      | cons g p =>
        rcases List.cons.inj he with ⟨rfl,hh⟩
        exact ih.1 p f q hh
    · intro p w time q he
      cases p with
      | nil =>
        have hh := (List.cons.inj he).1
        cases hh; exact hedge
      | cons g p =>
        rcases List.cons.inj he with ⟨rfl,hh⟩
        exact ih.2 p w time q hh

theorem scriptWalk_end {avoid adj r t L} (h : ScriptWalk avoid adj r L t) :
    robotAt r L=t := by
  induction h <;> simp_all [robotAt]

theorem releaseWalk {avoid adj} (r : Nat) (E : List Event)
    (safe : ∀ e∈E, e.source≠r ∧ e.target≠r ∧ avoid r e.source e.target) :
    ScriptWalk avoid adj r (releaseBlock E) r := by
  induction E with
  | nil => exact .nil _
  | cons e E ih =>
    have h := safe e (by simp)
    exact .release h.1 h.2.1 h.2.2 (ih (fun f hf=>safe f (by simp [hf])))

theorem moveWalk {avoid adj r u l} (walk : Walk adj r l u) (k : Nat) :
    ScriptWalk avoid adj r (moveBlock l k) u := by
  induction walk with
  | nil r => exact .nil _
  | cons hedge tail ih => exact .move hedge ih

theorem events_release (E : List Event) : events (releaseBlock E)=E := by
  induction E with
  | nil => rfl
  | cons e E ih => change e::events (releaseBlock E)=e::E; rw [ih]

theorem events_move (l : List Nat) (k : Nat) : events (moveBlock l k)=[] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

theorem traj_release (E : List Event) : trajectory (releaseBlock E)=[] := by
  induction E with
  | nil => rfl
  | cons e E ih => exact ih

theorem traj_move (l : List Nat) (k : Nat) : trajectory (moveBlock l k)=l := by
  induction l with
  | nil => rfl
  | cons x l ih => change x::trajectory (moveBlock l k)=x::l; rw [ih]

theorem filter_partition_perm {A : Type} (p : A→Bool) (L : List A) :
    L.Perm (L.filter p++L.filter (fun x=> !(p x))) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases h:p x with
    | true => simpa [h] using List.Perm.cons x ih
    | false =>
      have hh := (List.Perm.cons x ih).trans
        (List.perm_middle (a:=x) (l₁:=L.filter p) (l₂:=L.filter (fun x=> !(p x)))).symm
      simpa [h] using hh

theorem timed_releases (E : List Event) (k : Nat) (h : ∀ e∈E, e.epoch=k) :
    Timed (releaseBlock E) := by
  apply List.pairwise_map.mpr
  induction E with
  | nil => exact .nil
  | cons e E ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (fun f hf=>h f (by simp [hf]))⟩
    intro f hf
    change 2*e.epoch≤2*f.epoch
    rw [h e (by simp),h f (by simp [hf])]; omega

theorem timed_moves (l : List Nat) (k : Nat) : Timed (moveBlock l k) := by
  apply List.pairwise_map.mpr
  induction l with
  | nil => exact .nil
  | cons v l ih => exact List.pairwise_cons.mpr ⟨fun x hx=>Nat.le_refl _,ih⟩

structure BuiltScript (avoid : Nat→Nat→Nat→Prop) (adj : Nat→Nat→Prop)
    (r t : Nat) (words : List (List Nat)) (k : Nat) (E : List Event) where
  code : List Instr
  walk : ScriptWalk avoid adj r code t
  ordered : Timed code
  matching : (events code).Perm E
  trace : trajectory code=words.flatten
  moveAt : ∀ v time, .move v time∈code → ∃ i, i<words.length ∧ time=k+i ∧ v∈words.getD i []
  keyLower : ∀ x∈code, 2*k≤x.key

-- Construct the concrete chronological script from ANY finite list
-- of assigned release edges. Group each epoch's events before the
-- corresponding simple robot journey; no event is duplicated or lost.
theorem build_route_script {T : CutTree} {avoid : Nat→Nat→Nat→Prop} {words r t}
    (segs : SimpleSegments T r words t) :
    ∀ k E, (∀ e∈E, k≤e.epoch ∧ e.epoch<k+words.length) →
    (∀ e∈E, ∀ i, i<words.length → e.epoch=k+i →
      let robot := ((r::(words.take i).flatten).getLast?).getD r
      e.source≠robot ∧ e.target≠robot ∧ avoid robot e.source e.target) →
    Nonempty (BuiltScript avoid T.edge r t words k E) := by
  induction segs with
  | nil r =>
    intro k E hb safe
    cases E with
    | nil => exact ⟨⟨[],.nil _,.nil,.refl _,rfl,by intro v time h; contradiction,by simp⟩⟩
    | cons e E => have h := hb e (by simp); simp at h; omega
  | @cons r u t l L walk nd tail ih =>
    intro k E hb safe
    let F := E.filter (fun e=>e.epoch==k)
    let R := E.filter (fun e=>!(e.epoch==k))
    have ef : ∀ e∈F, e.epoch=k := by
      intro e he; exact of_decide_eq_true (by simpa using (List.mem_filter.mp he).2)
    have rmem : ∀ e∈R, e∈E ∧ e.epoch≠k := by
      intro e he
      have hh := List.mem_filter.mp he
      exact ⟨hh.1,by simpa using hh.2⟩
    have fmem : ∀ e∈F, e∈E := fun e he=>(List.mem_filter.mp he).1
    have fsafe : ∀ e∈F, e.source≠r ∧ e.target≠r ∧ avoid r e.source e.target := by
      intro e he
      simpa using safe e (fmem e he) 0 (by simp) (by simpa using ef e he)
    have rbounds : ∀ e∈R, k+1≤e.epoch ∧ e.epoch<k+1+L.length := by
      intro e he
      have hh := hb e (rmem e he).1
      have hn := (rmem e he).2
      simp only [List.length_cons] at hh
      omega
    have rsafe : ∀ e∈R, ∀ i, i<L.length → e.epoch=k+1+i →
        let robot := ((u::(L.take i).flatten).getLast?).getD u
        e.source≠robot ∧ e.target≠robot ∧ avoid robot e.source e.target := by
      intro e he i hi hepoch
      have h := safe e (rmem e he).1 (i+1) (by simp; omega) (by omega)
      simp only [List.take_succ_cons,List.flatten_cons] at h
      have heq : (r::(l++(L.take i).flatten)).getLast?=(u::(L.take i).flatten).getLast? := by
        change ((r::l)++(L.take i).flatten).getLast?=([u]++(L.take i).flatten).getLast?
        rw [List.getLast?_append,List.getLast?_append,walk_last walk,List.getLast?_singleton]
      rw [heq] at h
      have hsome : ∃ z, (u::(L.take i).flatten).getLast?=some z := by
        rw [List.getLast?_cons]; exact ⟨_,rfl⟩
      rcases hsome with ⟨z,hz⟩
      simpa [hz] using h
    rcases ih (k+1) R rbounds rsafe with ⟨B⟩
    let code := releaseBlock F++moveBlock l k++B.code
    have hwalk := scriptWalk_append (scriptWalk_append (releaseWalk r F fsafe) (moveWalk (avoid:=avoid) walk k)) B.walk
    have ft := timed_releases F k ef
    have mt := timed_moves l k
    have fmt : Timed (releaseBlock F++moveBlock l k) := by
      refine List.pairwise_append.mpr ⟨ft,mt,?_⟩
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨e,he,rfl⟩
      rcases List.mem_map.mp hy with ⟨v,hv,rfl⟩
      change 2*e.epoch≤2*k+1
      rw [ef e he]; omega
    have timed : Timed code := by
      refine List.pairwise_append.mpr ⟨fmt,B.ordered,?_⟩
      intro x hx y hy
      have hlow := B.keyLower y hy
      rcases List.mem_append.mp hx with hx|hx
      · rcases List.mem_map.mp hx with ⟨e,he,rfl⟩
        change 2*e.epoch≤y.key
        rw [ef e he]; omega
      · rcases List.mem_map.mp hx with ⟨v,hv,rfl⟩
        change 2*k+1≤y.key; omega
    have perm : (events code).Perm E := by
      unfold code
      rw [events_append,events_append,events_release,events_move,List.append_nil]
      exact (List.Perm.append_left _ B.matching).trans (filter_partition_perm (fun e=>e.epoch==k) E).symm
    refine ⟨⟨code,hwalk,timed,perm,?_,?_,?_⟩⟩
    · unfold code
      rw [trajectory_append,trajectory_append,traj_release,traj_move,B.trace]
      rfl
    · intro v time hm
      rcases List.mem_append.mp hm with hm|hm
      · rcases List.mem_append.mp hm with hm|hm
        · rcases List.mem_map.mp hm with ⟨e,he,h⟩; contradiction
        · rcases List.mem_map.mp hm with ⟨x,hx,eq⟩
          cases eq
          exact ⟨0,by simp,by omega,hx⟩
      · rcases B.moveAt v time hm with ⟨i,hi,he,hv⟩
        exact ⟨i+1,by simp; omega,by omega,hv⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · rcases List.mem_append.mp hx with hx|hx
        · rcases List.mem_map.mp hx with ⟨e,he,rfl⟩
          change 2*k≤2*e.epoch; rw [ef e he]; omega
        · rcases List.mem_map.mp hx with ⟨v,hv,rfl⟩
          change 2*k≤2*k+1; omega
      · have h := B.keyLower x hx
        omega

theorem script_cost_events (d : Nat→Nat→Nat) (L : List Instr) :
    scriptCost d L=cost d ((events L).map Event.pair) := by
  induction L with
  | nil => rfl
  | cons x L ih => cases x <;> simp [scriptCost,events,cost,Event.pair,ih]

#print axioms build_route_script
end P2775Temporal
