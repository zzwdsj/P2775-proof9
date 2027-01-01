import ScanReverse
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}
variable {es : List Receipt} {e : Receipt} {P : List Pulse} {q : Pulse} {Y : List Nat}
variable {M R : PairList Nat} {u k X U V : List Nat} {F : List Wire} {b : List Supply} {c : Nat}

def binAt (T : RootedTree) (s : Nat) (X : List Nat) (i : Nat) :=
  X.filter fun x => decide (level T s x=i)

theorem bin_mem : x∈binAt T s X i ↔ x∈X ∧ level T s x=i := by
  simp [binAt]
#print axioms bin_mem

theorem bin_perm (vs : T.valid s) (hx : OnAxis T s X) (nd : X.Nodup) :
    X.Perm ((List.range' 1 (T.dep s)).flatMap (binAt T s X)) := by
  apply same_points nd
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => List.filter_sublist.nodup nd,?_⟩
    have un : (List.range' 1 (T.dep s)).Nodup := List.nodup_range'
    apply un.imp
    intro i j ne x mx y my eq
    subst y
    exact ne ((bin_mem.mp mx).2.symm.trans (bin_mem.mp my).2)
  · intro x
    constructor
    · intro mx
      have hi := level_cap vs x
      exact List.mem_flatMap.mpr ⟨_,List.mem_range'_1.mpr ⟨hx x mx,by omega⟩,bin_mem.mpr ⟨mx,rfl⟩⟩
    · intro mx
      obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp mx
      exact (bin_mem.mp mem).1
#print axioms bin_perm

def stopAt (Q : List ParkEntry) (i : Nat) := if i∈layers Q then 1 else 0
def pulseAt (T : RootedTree) (s : Nat) (Q : List ParkEntry) (U V : List Nat) (i : Nat) : Pulse :=
  ⟨i,stopAt Q i,binAt T s V i,binAt T s U i⟩
def timeline (T : RootedTree) (s : Nat) (Q : List ParkEntry) (U V : List Nat) :=
  (List.range' 1 (T.dep s)).map (pulseAt T s Q U V)

theorem time_mem : q∈timeline T s Q U V ↔
    0<q.idx ∧ q.idx≤T.dep s ∧ q=pulseAt T s Q U V q.idx := by
  constructor
  · intro m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp mi
    exact ⟨lo,show i≤T.dep s by omega,rfl⟩
  · rintro ⟨lo,hi,h⟩
    exact List.mem_map.mpr ⟨_,List.mem_range'_1.mpr ⟨lo,by omega⟩,h.symm⟩
#print axioms time_mem

theorem time_calendar (good : Good T s Q) (U V : List Nat) :
    Calendar T s Q (timeline T s Q U V) := by
  refine ⟨good,?_,⟨List.pairwise_map.mpr (List.pairwise_lt_range' (s:=1) (n:=T.dep s)),?_⟩,
    fun _ m => (time_mem.mp m).1⟩
  · intro i
    constructor
    · intro m
      obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
      have p := (good.1 b mb).2
      exact ⟨pulseAt T s Q U V b.1,List.mem_map.mpr
        ⟨_,List.mem_range'_1.mpr ⟨p.positive,by have := p.interior; omega⟩,rfl⟩,
        if_pos m,rfl⟩
    · rintro ⟨q,m,st,rfl⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      simpa [pulseAt,stopAt] using st
  · intro q m x mx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp mx with h|h <;> exact (bin_mem.mp h).2
#print axioms time_calendar

theorem Matrix.timeline (g : Matrix T s Q E u k c M R Y)
    (vs : T.valid s) (good : Good T s Q) :
    let P := Scan.timeline T s Q (src R) (u++(k++dst R))
    (src R).Perm (P.flatMap Pulse.emit) ∧ (u++(k++dst R)).Perm (P.flatMap Pulse.use) := by
  have pm := swap_tasks Y u k R
  have cov := pm.nodup_iff.mp g.cover.1
  dsimp only [Scan.timeline]
  rw [List.flatMap_map,List.flatMap_map]
  constructor
  · apply bin_perm vs _ g.relND
    intro x m
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    exact (g.release e me).2.1
  · apply bin_perm vs _ (nodup_append_iff.mp cov).2.1
    intro x m
    exact task_vertex_positive (ascent_spine vs) good
      ((g.cover.2 x).mp (pm.mem_iff.mpr (List.mem_append_right _ m)))
#print axioms Matrix.timeline

end Scan
end P2775Temporal
