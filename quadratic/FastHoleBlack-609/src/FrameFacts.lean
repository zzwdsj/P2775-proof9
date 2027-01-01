import RouteNecessity
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Trace P2775Staged

theorem firstEpoch_mono (P : List Nat) {i j : Nat} (h : i≤j) :
    firstEpoch P i≤firstEpoch P j := by
  induction P with
  | nil => simp [firstEpoch]
  | cons r P ih =>
    unfold firstEpoch at *
    simp only [List.filter_cons]
    by_cases h1 : r<i <;> by_cases h2 : r<j <;> simp [h1,h2] <;> omega

theorem lastEpoch_mono (P : List Nat) {i j : Nat} (h : i≤j) :
    lastEpoch P i≤lastEpoch P j := by
  induction P with
  | nil => simp [lastEpoch]
  | cons r P ih =>
    unfold lastEpoch at *
    simp only [List.filter_cons]
    by_cases h1 : r≤i <;> by_cases h2 : r≤j <;> simp [h1,h2] <;> omega

structure FrameFacts (T : CutTree) (path : Nat→Nat) (n a k : Nat)
    (P : List ParkEntry) (f : Frame) : Prop where
  lower : a≤f.a
  strict : f.a<f.b
  upper : f.b≤n
  validStart : ValidEnd T path n f.a f.p
  validEnd : ValidEnd T path n f.b f.q
  endPark : ∀ z, f.q=some z → (f.b,z)∈P
  epoch : ∀ i, f.a≤i → i≤f.b → firstEpoch (layers P) i≤k ∧ k≤lastEpoch (layers P) i

theorem get_frame_facts {T path n} (sp : Spine T path n) (a : Nat) (p : Option Nat) (P : List ParkEntry)
    (ha : a<n) (hp : ValidEnd T path n a p) (parks : ValidParks T path n a P) :
    ∀ k, k<(frames n a p P).length → FrameFacts T path n a k P ((frames n a p P).getD k default) := by
  induction P generalizing a p with
  | nil =>
    intro k hk
    have eq : k=0 := by simp [frames] at hk; omega
    subst k
    change FrameFacts T path n a 0 [] ⟨a,n,p,none⟩
    exact ⟨Nat.le_refl _,ha,Nat.le_refl _,hp,by exact Nat.le_refl _,by intro z h; contradiction,
      by intro i hi hn; simp [firstEpoch,lastEpoch,layers]⟩
  | cons e P ih =>
    rcases e with ⟨r,z⟩
    have h := parks.1 (r,z) (by simp)
    have tail := parks_tail parks
    have hri := h.2.interior
    intro k hk
    cases k with
    | zero =>
      change FrameFacts T path n a 0 ((r,z)::P) ⟨a,r,p,some z⟩
      refine ⟨Nat.le_refl _,h.1,Nat.le_of_lt hri,hp,h.2,?_,?_⟩
      · intro w hw
        have eq : z=w := Option.some.inj hw
        subst w; simp
      · intro i hi hb
        change a≤i at hi
        change i≤r at hb
        have hzero := later_first_zero tail hb
        have hwhole : firstEpoch (layers ((r,z)::P)) i=0 := by
          have he : ¬r<i := by omega
          have eq : firstEpoch (layers ((r,z)::P)) i=firstEpoch (layers P) i := by simp [firstEpoch,layers,he]
          exact eq.trans hzero
        exact ⟨by omega,by omega⟩
    | succ k =>
      have hk' : k<(frames n r (some z) P).length := by simp [frames] at hk; omega
      have facts := ih r (some z) hri h.2 tail k hk'
      change FrameFacts T path n a (k+1) ((r,z)::P) ((frames n r (some z) P).getD k default)
      refine ⟨by have := facts.lower; omega,facts.strict,facts.upper,facts.validStart,facts.validEnd,?_,?_⟩
      · intro w hw; exact List.mem_cons.mpr (.inr (facts.endPark w hw))
      · intro i hi hb
        have hr : r≤i := by have := facts.lower; omega
        have hf := facts.epoch i hi hb
        have hl : lastEpoch (layers ((r,z)::P)) i=lastEpoch (layers P) i+1 := by simp [lastEpoch,layers,hr]
        rw [hl]
        by_cases hri' : r<i
        · have he : firstEpoch (layers ((r,z)::P)) i=firstEpoch (layers P) i+1 := by simp [firstEpoch,layers,hri']
          rw [he]; omega
        · have he : firstEpoch (layers ((r,z)::P)) i=firstEpoch (layers P) i := by simp [firstEpoch,layers,hri']
          rw [he]; omega

-- Each destination in a generated frame is a task (never the original
-- turning vertex). Its required lifetime includes this frame's epoch.
theorem frame_move_task {T path n P} (sp : Spine T path n) (hn : 0<n)
    (parks : ValidParks T path n 0 P) {k : Nat} (hk : k<(frames n 0 none P).length)
    {x} (hx : x∈Frame.word path ((frames n 0 none P).getD k default)) :
    x∈taskVertices path n P ∧
      firstEpoch (layers P) (project T.cuts (path 0) (path n) x)≤k ∧
      k≤lastEpoch (layers P) (project T.cuts (path 0) (path n) x) := by
  let f := (frames n 0 none P).getD k default
  have facts : FrameFacts T path n 0 k P f := get_frame_facts sp 0 none P hn (show 0≤n from Nat.zero_le _) parks k hk
  change x∈frameWord path f.a f.b f.p f.q at hx
  unfold frameWord at hx
  rcases List.mem_append.mp hx with hp|hq
  · rcases List.mem_append.mp hp with hp|hm
    · have hf : ∃ z, f.p=some z := by
        cases he:f.p with
        | none => simp [beginSteps,he] at hp
        | some z => exact ⟨z,rfl⟩
      rcases hf with ⟨z,he⟩
      have hpark : Parking T path n f.a z := by
        have h := facts.validStart
        change ValidEnd T path n f.a f.p at h
        rw [he] at h; exact h
      have eq : x=path f.a := by simp [beginSteps,he] at hp; exact hp
      have hir := hpark.positive
      have hian : f.a≤n := by have := facts.strict; have := facts.upper; omega
      have epi := facts.epoch f.a (by omega) (by have := facts.strict; omega)
      rw [eq,spine_project sp hian]
      refine ⟨?_,epi⟩
      apply List.mem_append.mpr
      exact .inl (mainRange_mem.mpr ⟨f.a,by omega,by omega,rfl⟩)
    · rcases mainRange_mem.mp hm with ⟨i,hi,hb,he⟩
      have hb' : i≤f.b := by have := facts.strict; omega
      have hian : i≤n := by have := facts.upper; omega
      have epi := facts.epoch i (by omega) hb'
      rw [he,spine_project sp hian]
      refine ⟨?_,epi⟩
      exact List.mem_append.mpr (.inl (mainRange_mem.mpr ⟨i,by omega,by omega,rfl⟩))
  · have hf : f.q=some x := by
      cases he:f.q with
      | none => simp [endSteps,he] at hq
      | some z =>
        simp [endSteps,he] at hq
        rw [hq]
    have hpark : Parking T path n f.b x := by
      have hh := facts.validEnd
      change ValidEnd T path n f.b f.q at hh
      rw [hf] at hh; exact hh
    have epi := facts.epoch f.b (by have := facts.strict; omega) (by omega)
    rw [parking_projection sp hpark]
    refine ⟨?_,epi⟩
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(f.b,x),facts.endPark x hf,rfl⟩))

-- After the prefix of earlier parks, the following frame starts at
-- that park's side neighbour.
theorem frame_after_park (path : Nat→Nat) (n a : Nat) (p : Option Nat)
    (pre post : List ParkEntry) (r z : Nat) :
    Frame.start path ((frames n a p (pre++(r,z)::post)).getD (pre.length+1) default)=z := by
  induction pre generalizing a p with
  | nil =>
    change Frame.start path ((frames n r (some z) post).getD 0 default)=z
    unfold Frame.start endpointVertex
    rw [(frames_first n r (some z) post).2]
    rfl
  | cons e pre ih =>
    rcases e with ⟨u,w⟩
    simpa [frames] using ih u (some w)

#print axioms get_frame_facts
#print axioms frame_move_task
#print axioms frame_after_park
end P2775Temporal
