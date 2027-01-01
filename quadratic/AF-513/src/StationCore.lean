import CountInterface
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}

variable {q : Option Nat} {c : List Nat} {a' l' : List Supply}

def home (T : RootedTree) (y h : Nat) := mainRange (ascent T y) 0 h

def supplyHome (T : RootedTree) (y : Nat) (q : Option Nat) (x : Nat) : Wire :=
  match q with
  | none => Own x
  | some z => if x=ascent T y 2 then ((true,z),x) else Own x

def core (T : RootedTree) (y h : Nat) (q : Option Nat) :=
  (home T y h).map (supplyHome T y q)

def Supported (T : RootedTree) (y h : Nat) (P : List ParkEntry) (W : List Wire) (q : Option Nat) :=
  ∀ x, q=some x → 2≤h ∧ ∃ z, (1,z)∈P ∧ ((false,ascent T y 2),z)∈W

theorem core_targets (T : RootedTree) (y h : Nat) (q : Option Nat) :
    (core T y h q).map Prod.snd=home T y h := by
  have e : Prod.snd ∘ supplyHome T y q=id := by
    funext x
    cases q <;> simp [supplyHome,Own] <;> split <;> rfl
  rw [core,List.map_map,e,List.map_id]

theorem rear_covers (ax : Axis T y s h) (pk : Good T y P) :
    Covers (Before T y h P) (home T y h ++ R.map Prod.snd ++ c) ↔
    Covers (fun z => z∈P.map Prod.snd) (R.map Prod.snd ++ c) := by
  have dis : ∀ x∈home T y h, ∀ z∈P.map Prod.snd, x≠z := by
    intro x mx z mz
    obtain ⟨i,_,hi,rfl⟩ := mainRange_mem.mp mx
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mz
    exact (park_off_spine (ascent_spine ax.vy) (pk.1 _ me).2 (by have := ax.bound; omega)).symm
  have nd : (home T y h).Nodup := (List.nodup_cons.mp
    (mainWalk_nodup (ascent_spine ax.vy) 0 h (by have := ax.bound; omega))).2
  rw [List.append_assoc]
  have mem : ∀ v, Before T y h P v ↔ v∈home T y h ∨ v∈P.map Prod.snd := by
    simp [Before,home,mainRange_mem]
  generalize R.map Prod.snd ++ c = V
  simp only [Covers,mem,nodup_append_iff,List.mem_append]
  constructor
  · rintro ⟨⟨_,n,d⟩,cover⟩
    refine ⟨n,fun z => ?_⟩
    constructor
    · intro m
      exact ((cover z).mp (.inr m)).resolve_left fun h => d _ h _ m rfl
    · intro m
      exact ((cover z).mpr (.inr m)).resolve_left fun h => dis _ h _ m rfl
  · rintro ⟨n,eq⟩
    exact ⟨⟨nd,n,fun x mx z mz => dis x mx z ((eq z).mp mz)⟩,
      fun z => or_congr Iff.rfl (eq z)⟩

theorem Supported.centered (ax : Axis T y s h) (sup : Supported T y h P R q) :
    Centered T y h P (core T y h q ++ R) := by
  intro i lo hi
  have m : supplyHome T y q (ascent T y i)∈core T y h q ++ R :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_,mainRange_mem.mpr ⟨i,lo,by omega,rfl⟩,rfl⟩)
  cases q with
  | none => exact .inl m
  | some x =>
    obtain ⟨two,z,pz,mz⟩ := sup x rfl
    by_cases eq : ascent T y i=ascent T y 2
    · have ii : level T y (ascent T y i)=i := spine_project (ascent_spine ax.vy) (Nat.le_trans hi ax.bound)
      have jj : level T y (ascent T y 2)=2 := spine_project (ascent_spine ax.vy) (Nat.le_trans two ax.bound)
      rw [eq,jj] at ii
      subst i
      exact .inr ⟨rfl,x,z,by simpa [supplyHome] using m,List.mem_append_right _ mz,pz⟩
    · exact .inl (by simpa [supplyHome,eq] using m)

theorem Centered.core_sub (c : Centered T y h P L) :
    ∃ q, core T y h q ⊆ L ∧ Supported T y h P L q := by
  by_cases e : 2≤h ∧ Own (ascent T y 2)∉L
  · obtain ⟨_,x,z,rel,pay,pz⟩ := (c 2 (by decide) e.1).resolve_left e.2
    refine ⟨some x,?_,fun _ _ => ⟨e.1,z,pz,pay⟩⟩
    intro w mw
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mw
    obtain ⟨i,lo,hi,rfl⟩ := mainRange_mem.mp mv
    by_cases eq : ascent T y i=ascent T y 2
    · simpa [supplyHome,eq] using rel
    · simp only [supplyHome,if_neg eq]
      exact (c _ lo (by omega)).resolve_right fun t => eq (by rw [t.1])
  · refine ⟨none,?_,by simp [Supported]⟩
    intro w mw
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mw
    obtain ⟨i,lo,hi,rfl⟩ := mainRange_mem.mp mv
    rcases c i lo (by omega) with own|⟨rfl,_⟩
    · exact own
    · exact Classical.byContradiction fun ne => e ⟨by omega,ne⟩

#print axioms core_targets
#print axioms rear_covers
#print axioms Supported.centered
#print axioms Centered.core_sub

end P2775Temporal
