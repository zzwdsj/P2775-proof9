import StationRelease
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j k r z h v : Nat} {A B D H J : Holes} {P Q : List ParkEntry}
variable {L M N R U K I F : List Wire} {b : Supply} {p : PairList Nat}
variable {q : Option Nat} {c : List Nat} {m g : Nat} {d : List Nat} {need : Bool}

variable {o t : Bins}

def stillHere (R : List Wire) (q : Option Nat) (o : Bins) : Bins :=
  let side := fun x => decide ((false,x)∉R.map Prod.fst)
  ⟨o.G.filter side,o.S.filter side,
    o.Y.filter (fun x => decide (q≠some x ∧ (true,x)∉R.map Prod.fst))⟩

def Bins.side (t : Bins) (f : Bool) := if f then t.G++t.S else []
def Bins.turn (t : Bins) (ls : List Nat) (f : Bool) :=
  if (ls≠[] ↔ f=true) then t.Y else []

def names (T : RootedTree) (y h : Nat) (P : List ParkEntry) (f : Bool) (t : Bins) :=
  (t.side f).map (Prod.mk false) ++
  (t.turn (layers P) f ++ relPoints T y h P f).map (Prod.mk true)

theorem Inventory.sep (inv : Inventory T y s h A o) (vy : T.valid y) :
    (o.G++o.S).Nodup := by
  refine nodup_append_iff.mpr ⟨inv.peer.unique,inv.other.unique,?_⟩
  rintro x gx _ sx rfl
  have a := ((inv.peer.mem _).mp gx).2.level_eq vy
  obtain ⟨_,lt,b⟩ := (inv.other.mem _).mp sx
  have := b.level_eq vy
  omega

theorem before_pos (ax : Axis T y s h) (pk : Good T y P) (m : Before T y h P x) :
    0<level T y x := by
  rcases m with ⟨i,lo,hi,rfl⟩|m
  · rw [show level T y (ascent T y i)=i from spine_project (ascent_spine ax.vy) (Nat.le_trans hi ax.bound)]
    exact lo
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
  rw [show level T y e.2=e.1 from parking_projection (ascent_spine ax.vy) (pk.1 _ me).2]
  exact (pk.1 _ me).1

theorem tagged_nd {l r : List Nat} (nl : l.Nodup) (nr : r.Nodup) :
    (l.map (Prod.mk false) ++ r.map (Prod.mk true)).Nodup := by
  simp [List.Nodup,List.pairwise_append,List.pairwise_map,
    show l.Pairwise (fun a b => ¬a=b) from nl,show r.Pairwise (fun a b => ¬a=b) from nr]

theorem Inventory.names_nd (inv : Inventory T y s h A o) (ax : Axis T y s h)
    (pk : Good T y P) (R : List Wire) (q : Option Nat) (f : Bool) :
    (names T y h P f (stillHere R q o)).Nodup := by
  apply tagged_nd
  · unfold Bins.side
    split
    · dsimp only [stillHere]
      rw [← List.filter_append]
      exact List.filter_sublist.nodup (inv.sep ax.vy)
    · exact .nil
  · refine nodup_append_iff.mpr ⟨?_,rel_nd ax pk f,?_⟩
    · unfold Bins.turn
      split
      · exact List.filter_sublist.nodup inv.turn.unique
      · exact .nil
    · rintro x mx _ mz rfl
      have pos := before_pos ax pk ((rel_mem _ _ _ _ _ _).mp mz).1
      unfold Bins.turn at mx
      split at mx
      · have := ((inv.turn.mem _).mp (List.mem_filter.mp mx).1).2
        omega
      · contradiction

theorem mem_initial (inv : Inventory T y s h A o) (R : List Wire) (q : Option Nat) (f : Bool) :
    (false,x)∈names T y h P f (stillHere R q o) ↔
    (false,x)∉R.map Prod.fst ∧ A x=true ∧
      (SideAt T y 1 x ∨ (1<h ∧ SideAt T y h x)) ∧ f=true := by
  cases f <;> simp [names,Bins.side,stillHere,inv.peer.mem,inv.other.mem] <;> grind

theorem mem_release (inv : Inventory T y s h A o) (R : List Wire) (q : Option Nat) (f : Bool) :
    (true,x)∈names T y h P f (stillHere R q o) ↔
    (q≠some x ∧ (true,x)∉R.map Prod.fst ∧ A x=true ∧ level T y x=0 ∧ (P≠[] ↔ f=true)) ∨
    x∈relPoints T y h P f := by
  simp [names]
  refine or_congr ?_ Iff.rfl
  unfold Bins.turn
  have e : layers P≠[] ↔ P≠[] := by simp [layers]
  simp only [e]
  split <;> simp [stillHere,inv.turn.mem] <;> grind

#print axioms Inventory.sep
#print axioms before_pos
#print axioms tagged_nd
#print axioms Inventory.names_nd
#print axioms mem_initial
#print axioms mem_release

end P2775Temporal
