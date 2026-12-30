import SegmentSnapshots
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Trace P2775Staged

-- Interval of consecutive spine vertices following path a.
def mainRange (path : Nat→Nat) (a len : Nat) : List Nat :=
  (List.range' (a+1) len).map path

theorem mainRange_mem {path : Nat→Nat} {a len x} :
    x∈mainRange path a len ↔ ∃ i, a<i ∧ i≤a+len ∧ x=path i := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨j,hj,he⟩
    rcases List.mem_range'.mp hj with ⟨i,hi,eq⟩
    simp at eq
    exact ⟨j,by omega,by omega,he.symm⟩
  · intro h
    rcases h with ⟨i,h1,h2,rfl⟩
    refine List.mem_map.mpr ⟨i,?_,rfl⟩
    refine List.mem_range'.mpr ⟨i-(a+1),by omega,?_⟩
    simp; omega

theorem mainRange_cons (path : Nat→Nat) (a len : Nat) :
    mainRange path a (len+1)=path (a+1)::mainRange path (a+1) len := by
  simp [mainRange,List.range'_succ]

theorem mainWalk {T path n} (sp : Spine T path n) (a len : Nat) (h : a+len≤n) :
    Walk T.edge (path a) (mainRange path a len) (path (a+len)) := by
  induction len generalizing a with
  | zero => simpa [mainRange,List.range'] using (Walk.nil (adj:=T.edge) (path a))
  | succ len ih =>
    rw [mainRange_cons]
    have next := ih (a+1) (by omega)
    have eq : a+1+len=a+(len+1) := by omega
    rw [eq] at next
    exact .cons (spine_edge sp (by omega)) next

theorem spine_injective {T path n} (sp : Spine T path n) {i j} (hi : i≤n) (hj : j≤n)
    (h : path i=path j) : i=j := by
  by_cases hle : i≤j
  · have hh := sp.geodesic i j hle hj
    rw [h,dist_diag] at hh; omega
  · have hh := sp.geodesic j i (by omega) hi
    rw [←h,dist_diag] at hh; omega

theorem mainWalk_nodup {T path n} (sp : Spine T path n) (a len : Nat) (h : a+len≤n) :
    (path a::mainRange path a len).Nodup := by
  induction len generalizing a with
  | zero => simp [mainRange,List.range']
  | succ len ih =>
    rw [mainRange_cons]
    refine List.nodup_cons.mpr ⟨?_,ih (a+1) (by omega)⟩
    intro he
    rcases List.mem_cons.mp he with h1|h2
    · have hh := spine_injective sp (by omega) (by omega) h1
      omega
    · rcases mainRange_mem.mp h2 with ⟨i,hi,hile,he⟩
      have hh := spine_injective sp (i:=a) (j:=i) (by omega) (by omega) he
      omega

theorem park_off_spine {T path n r z} (sp : Spine T path n) (P : Parking T path n r z)
    {i} (hi : i≤n) : z≠path i := by
  intro eq
  have hh := parking_projection sp P
  rw [eq,spine_project sp hi] at hh
  have hn := CutTree.edge_ne P.edge
  apply hn
  rw [eq,hh]

theorem nodup_append_iff {A : Type} {L R : List A} :
    (L++R).Nodup ↔ L.Nodup ∧ R.Nodup ∧ ∀ x∈L, ∀ y∈R, x≠y :=
  List.pairwise_append

-- Endpoints of a simple journey: either on the main path, or the
-- parked neighbour at that layer. Each choice carries its geometry.
inductive Endpoint (T : CutTree) (path : Nat→Nat) (n : Nat) : Nat→Nat→Prop where
  | center {i} : i≤n → Endpoint T path n i (path i)
  | side {i z} : Parking T path n i z → Endpoint T path n i z

def beginSteps (path : Nat→Nat) (a : Nat) (startPark : Option Nat) : List Nat :=
  match startPark with
  | none => []
  | some _ => [path a]

def endSteps (endPark : Option Nat) : List Nat := endPark.toList

def frameWord (path : Nat→Nat) (a b : Nat) (startPark endPark : Option Nat) : List Nat :=
  beginSteps path a startPark++mainRange path a (b-a)++endSteps endPark

def endpointVertex (path : Nat→Nat) (i : Nat) (park : Option Nat) : Nat :=
  park.getD (path i)

def ValidEnd (T : CutTree) (path : Nat→Nat) (n i : Nat) (park : Option Nat) : Prop :=
  match park with
  | none => i≤n
  | some z => Parking T path n i z

theorem end_projection {T path n i p} (sp : Spine T path n)
    (h : ValidEnd T path n i p) :
    project T.cuts (path 0) (path n) (endpointVertex path i p)=i := by
  cases p with
  | none => exact spine_project sp h
  | some z => exact parking_projection sp h

theorem frameWalk {T path n a b p q} (sp : Spine T path n)
    (hab : a<b) (hb : b≤n) (hp : ValidEnd T path n a p) (hq : ValidEnd T path n b q) :
    Walk T.edge (endpointVertex path a p) (frameWord path a b p q) (endpointVertex path b q) := by
  have middle := mainWalk sp a (b-a) (by omega)
  have eq : a+(b-a)=b := by omega
  rw [eq] at middle
  cases p with
  | none =>
    cases q with
    | none => simpa [frameWord,beginSteps,endSteps,endpointVertex] using middle
    | some z =>
      have tail : Walk T.edge (path b) [z] z := .cons hq.edge (.nil _)
      exact by simpa [frameWord,beginSteps,endSteps,endpointVertex] using Walk.join middle tail
  | some z =>
    have start : Walk T.edge z [path a] (path a) := .cons (CutTree.edge_symm hp.edge) (.nil _)
    cases q with
    | none => simpa [frameWord,beginSteps,endSteps,endpointVertex] using Walk.join start middle
    | some w =>
      have tail : Walk T.edge (path b) [w] w := .cons hq.edge (.nil _)
      simpa [frameWord,beginSteps,endSteps,endpointVertex] using Walk.join (Walk.join start middle) tail

theorem frame_contains_spine {path : Nat→Nat} {a b : Nat} {p q : Option Nat} {i}
    (hab : a≤b) (hi : a≤i) (hj : i≤b) :
    path i∈endpointVertex path a p::frameWord path a b p q := by
  by_cases he : a=i
  · subst i
    cases p <;> simp [endpointVertex,frameWord,beginSteps]
  · have hm : path i∈mainRange path a (b-a) :=
      mainRange_mem.mpr ⟨i,by omega,by omega,rfl⟩
    simp [frameWord,hm]

theorem frame_contains_start {path : Nat→Nat} {a b : Nat} {p q : Option Nat} :
    endpointVertex path a p∈endpointVertex path a p::frameWord path a b p q := by simp

theorem frame_contains_end_park {path : Nat→Nat} {a b z : Nat} {p : Option Nat} :
    z∈endpointVertex path a p::frameWord path a b p (some z) := by simp [frameWord,endSteps]

theorem frame_nodup {T path n a b p q} (sp : Spine T path n)
    (hab : a<b) (hb : b≤n) (hp : ValidEnd T path n a p) (hq : ValidEnd T path n b q) :
    (endpointVertex path a p::frameWord path a b p q).Nodup := by
  let core := path a::mainRange path a (b-a)
  have coreND : core.Nodup := mainWalk_nodup sp a (b-a) (by omega)
  have coreMem : ∀ x∈core, ∃ i, i≤n ∧ x=path i := by
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · exact ⟨a,by omega,h⟩
    · rcases mainRange_mem.mp h with ⟨i,hi,hj,he⟩
      exact ⟨i,by omega,he⟩
  have off : ∀ {r z}, Parking T path n r z → z∉core := by
    intro r z h hx
    rcases coreMem z hx with ⟨i,hi,eq⟩
    exact park_off_spine sp h hi eq
  cases p with
  | none =>
    cases q with
    | none => simpa [endpointVertex,frameWord,beginSteps,endSteps,core] using coreND
    | some z =>
      have h : (core++[z]).Nodup := by
        apply nodup_append_iff.mpr
        refine ⟨coreND,by simp,?_⟩
        intro x hx y hy
        have he : y=z := by simpa using hy
        subst y
        exact fun eq=>off hq (eq ▸ hx)
      simpa [endpointVertex,frameWord,beginSteps,endSteps,core] using h
  | some z =>
    have hcore : (z::core).Nodup := List.nodup_cons.mpr ⟨off hp,coreND⟩
    cases q with
    | none => simpa [endpointVertex,frameWord,beginSteps,endSteps,core] using hcore
    | some w =>
      have hne : z≠w := by
        intro he
        have h1 := parking_projection sp hp
        have h2 := parking_projection sp hq
        rw [he] at h1
        omega
      have h : ((z::core)++[w]).Nodup := by
        refine nodup_append_iff.mpr ⟨hcore,by simp,?_⟩
        intro x hx y hy
        have he : y=w := by simpa using hy
        subst y
        rcases List.mem_cons.mp hx with he|he
        · exact he.symm ▸ hne
        · exact fun h=>off hq (h ▸ he)
      simpa [endpointVertex,frameWord,beginSteps,endSteps,core] using h

#print axioms frameWalk
#print axioms frame_nodup
end P2775Temporal
