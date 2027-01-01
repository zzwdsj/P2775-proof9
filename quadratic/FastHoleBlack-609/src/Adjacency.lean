import SeedRound
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

structure Adj (T : RootedTree) where
  g : Nat → List Nat
  nd : ∀ u, T.valid u → (g u).Nodup
  edges : ∀ u, T.valid u → ∀ v, v∈g u ↔ T.edge u v

def Adj.kids (G : Adj T) (u : Nat) := (G.g u).filter (· != T.par u)

theorem Adj.kid (G : Adj T) (vu : T.valid u) (nu : u≠T.root) :
    y∈G.kids u ↔ T.valid y ∧ Child T.par T.root u y := by
  simp only [Adj.kids,List.mem_filter,G.edges u vu,bne_iff_ne]
  constructor
  · rintro ⟨⟨_,vy,h⟩,ne⟩
    exact ⟨vy,h.resolve_left (fun q => ne q.2.symm)⟩
  · rintro ⟨vy,c⟩
    exact ⟨⟨vu,vy,.inr c⟩,child_not_parent T vu vy nu c⟩
#print axioms Adj.kid

theorem Adj.child_list (G : Adj T) (vu : T.valid u) : ChildList T u (G.kids u) := by
  refine ⟨vu,List.filter_sublist.nodup (G.nd _ vu),?_⟩
  intro z m
  exact rooted_edge_to_cut T ((G.edges u vu _).mp (List.mem_filter.mp m).1)
#print axioms Adj.child_list

theorem Adj.next (G : Adj T) (vu : T.valid u) (nu : u≠T.root)
    (vx : T.valid x) (mem : u∈T.anc x) (ne : x≠u) :
    ∃ y∈G.kids u, y∈T.anc x := by
  suffices ∀ n x, T.valid x → T.dep x≤n → u∈T.anc x → x≠u →
      ∃ y∈G.kids u, y∈T.anc x from this _ x vx (Nat.le_refl _) mem ne
  intro n
  induction n with
  | zero =>
    intro z vz le h ne
    have := ancestor_properties T vz u h
    exact False.elim (ne (this.2.2.1 (by omega)).symm)
  | succ k ih =>
    intro z vz le h ne
    have nz : z≠T.root := by
      rintro rfl
      rw [T.anc_root,List.mem_singleton] at h
      exact nu h
    by_cases e : T.par z=u
    · exact ⟨z,(G.kid vu nu).mpr ⟨vz,nz,e⟩,T.anc_self z⟩
    rw [T.anc_step vz nz] at h
    have := T.depth_step z vz nz
    obtain ⟨y,my,m⟩ := ih _ (T.parent_mem z vz nz) (by omega)
      ((List.mem_cons.mp h).resolve_left (Ne.symm ne)) e
    exact ⟨y,my,by rw [T.anc_step vz nz]; exact .tail _ m⟩
#print axioms Adj.next
end Scan
end P2775Temporal
