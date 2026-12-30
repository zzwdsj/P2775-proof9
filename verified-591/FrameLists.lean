import SpineFrames
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Trace P2775Staged

abbrev ParkEntry := Nat×Nat

structure Frame where
  a : Nat
  b : Nat
  p : Option Nat
  q : Option Nat
  deriving Inhabited

def Frame.word (path : Nat→Nat) (f : Frame) := frameWord path f.a f.b f.p f.q
def Frame.start (path : Nat→Nat) (f : Frame) := endpointVertex path f.a f.p

def frames (n a : Nat) (p : Option Nat) : List ParkEntry→List Frame
  | [] => [⟨a,n,p,none⟩]
  | (r,z)::P => ⟨a,r,p,some z⟩::frames n r (some z) P

def ValidParks (T : CutTree) (path : Nat→Nat) (n a : Nat) (P : List ParkEntry) : Prop :=
  (∀ e∈P, a<e.1 ∧ Parking T path n e.1 e.2) ∧ P.Pairwise (fun e f=>e.1<f.1)

theorem parks_tail {T path n a e P} (h : ValidParks T path n a (e::P)) :
    ValidParks T path n e.1 P :=
  ⟨fun f hf=>⟨(List.pairwise_cons.mp h.2).1 f hf,(h.1 f (by simp [hf])).2⟩,
    (List.pairwise_cons.mp h.2).2⟩

theorem frames_len (n a : Nat) (p : Option Nat) (P : List ParkEntry) :
    (frames n a p P).length=P.length+1 := by
  induction P generalizing a p with
  | nil => rfl
  | cons e P ih => rcases e with ⟨r,z⟩; simp [frames,ih,Nat.add_assoc]

theorem frames_first (n a : Nat) (p : Option Nat) (P : List ParkEntry) :
    ((frames n a p P).getD 0 default).a=a ∧ ((frames n a p P).getD 0 default).p=p := by
  cases P with
  | nil => exact ⟨rfl,rfl⟩
  | cons e P => rcases e; exact ⟨rfl,rfl⟩

theorem frames_simple {T path n} (sp : Spine T path n) (a : Nat) (p : Option Nat) (P : List ParkEntry)
    (ha : a<n) (hp : ValidEnd T path n a p) (parks : ValidParks T path n a P) :
    SimpleSegments T (endpointVertex path a p) ((frames n a p P).map (Frame.word path)) (path n) := by
  induction P generalizing a p with
  | nil =>
    have w := frameWalk sp (p:=p) (q:=none) ha (by omega : n≤n) hp (by exact Nat.le_refl _)
    have nd := frame_nodup sp (p:=p) (q:=none) ha (by omega : n≤n) hp (by exact Nat.le_refl _)
    exact .cons w nd (.nil _)
  | cons e P ih =>
    rcases e with ⟨r,z⟩
    have h := parks.1 (r,z) (by simp)
    have tail := parks_tail parks
    have hri : r<n := h.2.interior
    have w := frameWalk sp (p:=p) (q:=some z) h.1 (by omega : r≤n) hp h.2
    have nd := frame_nodup sp (p:=p) (q:=some z) h.1 (by omega : r≤n) hp h.2
    exact .cons w nd (ih r (some z) hri h.2 tail)

theorem frames_starts {T path n} (sp : Spine T path n) (a : Nat) (p : Option Nat) (P : List ParkEntry)
    (ha : a<n) (hp : ValidEnd T path n a p) (parks : ValidParks T path n a P) :
    ∀ k, k<(frames n a p P).length →
    (endpointVertex path a p::(((frames n a p P).map (Frame.word path)).take k).flatten).getLast?=
      some (Frame.start path ((frames n a p P).getD k default)) := by
  induction P generalizing a p with
  | nil =>
    intro k hk
    have eq : k=0 := by simp [frames] at hk; omega
    subst k; rfl
  | cons e P ih =>
    rcases e with ⟨r,z⟩
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      have h := parks.1 (r,z) (by simp)
      have tail := parks_tail parks
      have hri : r<n := h.2.interior
      have hbound : k < (frames n r (some z) P).length := by simp [frames] at hk; omega
      have hh := ih r (some z) hri h.2 tail k hbound
      have w := frameWalk sp (p:=p) (q:=some z) h.1 (by omega : r≤n) hp h.2
      simp only [frames,List.map_cons,List.take_succ_cons,List.flatten_cons,List.getD_cons_succ]
      change ((endpointVertex path a p::frameWord path a r p (some z))++(((frames n r (some z) P).map (Frame.word path)).take k).flatten).getLast?=_
      rw [List.getLast?_append,walk_last w]
      change ([z]++(((frames n r (some z) P).map (Frame.word path)).take k).flatten).getLast?=_ at hh
      rw [List.getLast?_append,List.getLast?_singleton] at hh
      exact hh

def layers (P : List ParkEntry) : List Nat := P.map Prod.fst

theorem layers_ordered {T path n a P} (h : ValidParks T path n a P) :
    (layers P).Pairwise (·<·) := List.pairwise_map.mpr h.2

theorem filter_empty_if {P : List Nat} {p : Nat→Bool} (h : ∀ x∈P, p x=false) : P.filter p=[] := by
  induction P with
  | nil => rfl
  | cons x P ih => simp [h x (by simp),ih (fun y hy=>h y (by simp [hy]))]

theorem later_first_zero {T path n a P} (parks : ValidParks T path n a P) {i} (hi : i≤a) :
    firstEpoch (layers P) i=0 := by
  unfold firstEpoch
  have hf : (layers P).filter (· < i)=[] := by
    apply filter_empty_if
    intro x hx
    rcases List.mem_map.mp hx with ⟨e,he,rfl⟩
    have h := (parks.1 e he).1
    simp; omega
  rw [hf]; rfl

theorem later_last_zero {T path n a P} (parks : ValidParks T path n a P) {i} (hi : i≤a) :
    lastEpoch (layers P) i=0 := by
  unfold lastEpoch
  have hf : (layers P).filter (· ≤ i)=[] := by
    apply filter_empty_if
    intro x hx
    rcases List.mem_map.mp hx with ⟨e,he,rfl⟩
    have h := (parks.1 e he).1
    simp; omega
  rw [hf]; rfl

theorem frame_center_lifetime {T path n} (sp : Spine T path n) (a : Nat) (p : Option Nat) (P : List ParkEntry)
    (ha : a<n) (hp : ValidEnd T path n a p) (parks : ValidParks T path n a P) :
    ∀ i k, a≤i → i≤n → firstEpoch (layers P) i≤k → k≤lastEpoch (layers P) i →
      k<(frames n a p P).length →
      path i∈(Frame.start path ((frames n a p P).getD k default))::
        Frame.word path ((frames n a p P).getD k default) := by
  induction P generalizing a p with
  | nil =>
    intro i k hi hn hfirst hlast hk
    have he : k=0 := by simp [lastEpoch,layers] at hlast; omega
    subst k
    exact frame_contains_spine (path:=path) (a:=a) (b:=n) (p:=p) (q:=none) (by omega) hi hn
  | cons e P ih =>
    rcases e with ⟨r,z⟩
    have h := parks.1 (r,z) (by simp)
    have tail := parks_tail parks
    have hri := h.2.interior
    intro i k hi hn hfirst hlast hk
    cases k with
    | zero =>
      have hb : i≤r := by
        by_cases hh : i≤r
        · exact hh
        · simp [firstEpoch,layers,show r<i from by omega] at hfirst
      exact frame_contains_spine (path:=path) (a:=a) (b:=r) (p:=p) (q:=some z) (by omega) hi hb
    | succ k =>
      have hr : r≤i := by
        by_cases hh : r≤i
        · exact hh
        · have h0 := later_last_zero tail (i:=i) (by omega)
          have he : lastEpoch (layers ((r,z)::P)) i=lastEpoch (layers P) i := by
            simp [lastEpoch,layers,show ¬r≤i from by omega]
          rw [he,h0] at hlast
          omega
      have hlast' : k≤lastEpoch (layers P) i := by
        have he : lastEpoch (layers ((r,z)::P)) i=lastEpoch (layers P) i+1 := by
          simp [lastEpoch,layers,hr]
        rw [he] at hlast; omega
      have hfirst' : firstEpoch (layers P) i≤k := by
        by_cases he : r<i
        · have h1 : firstEpoch (layers ((r,z)::P)) i=firstEpoch (layers P) i+1 := by
            simp [firstEpoch,layers,he]
          rw [h1] at hfirst; omega
        · rw [later_first_zero tail (i:=i) (by omega)]; omega
      exact ih r (some z) hri h.2 tail i k hr hn hfirst' hlast' (by simp [frames] at hk; omega)

theorem frame_park_lifetime {T path n} (sp : Spine T path n) (a : Nat) (p : Option Nat) (P : List ParkEntry)
    (ha : a<n) (hp : ValidEnd T path n a p) (parks : ValidParks T path n a P) :
    ∀ r z, (r,z)∈P → ∀ k, firstEpoch (layers P) r≤k → k≤lastEpoch (layers P) r →
      k<(frames n a p P).length →
      z∈(Frame.start path ((frames n a p P).getD k default))::
        Frame.word path ((frames n a p P).getD k default) := by
  induction P generalizing a p with
  | nil => intro r z hm; contradiction
  | cons e P ih =>
    rcases e with ⟨u,w⟩
    have h := parks.1 (u,w) (by simp)
    have tail := parks_tail parks
    intro r z hm k hfirst hlast hk
    rcases List.mem_cons.mp hm with eq|hm
    · have er : r=u := congrArg Prod.fst eq
      have ez : z=w := congrArg Prod.snd eq
      subst r; subst z
      have he : lastEpoch (layers ((u,w)::P)) u=1 := by
        have h0 := later_last_zero tail (i:=u) (by omega)
        have eq : lastEpoch (layers ((u,w)::P)) u=lastEpoch (layers P) u+1 := by simp [lastEpoch,layers]
        rw [eq,h0]
      rw [he] at hlast
      cases k with
      | zero => exact frame_contains_end_park
      | succ k =>
        have heq : k=0 := by omega
        subst k
        have hh := frames_first n u (some w) P
        change w∈Frame.start path ((frames n u (some w) P).getD 0 default)::_
        have hstart : Frame.start path ((frames n u (some w) P).getD 0 default)=w := by
          unfold Frame.start endpointVertex; rw [hh.2]; rfl
        rw [hstart]; simp
    · have hur : u<r := (List.pairwise_cons.mp parks.2).1 (r,z) hm
      have hf : firstEpoch (layers ((u,w)::P)) r=firstEpoch (layers P) r+1 := by simp [firstEpoch,layers,hur]
      have hl : lastEpoch (layers ((u,w)::P)) r=lastEpoch (layers P) r+1 := by simp [lastEpoch,layers,Nat.le_of_lt hur]
      rw [hf] at hfirst
      rw [hl] at hlast
      cases k with
      | zero => omega
      | succ k => exact ih u (some w) h.2.interior h.2 tail r z hm k (by omega) (by omega) (by simp [frames] at hk; omega)

#print axioms frames_simple
#print axioms frames_starts
#print axioms frame_center_lifetime
#print axioms frame_park_lifetime
end P2775Temporal
