import Adjacency
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def Adj.dfs (G : Adj T) : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,u => u::(G.kids u).flatMap (G.dfs k)

theorem in_limb (vy : T.valid y) (cy : Child T.par T.root u y) (vx : T.valid x) :
    limb T u y x=true ↔ y∈T.anc x := by
  rw [limb_true,← cy.2]
  exact child_branch T vy cy.1 vx
#print axioms in_limb

theorem Adj.dfs_spec (G : Adj T) (vu : T.valid u) (nu : u≠T.root)
    (room : T.vertices.length<T.dep u+n) :
    (G.dfs n u).Nodup ∧ ∀ x, x∈G.dfs n u ↔ T.valid x ∧ u∈T.anc x := by
  induction n generalizing u with
  | zero => have := depth_size vu; omega
  | succ n ih =>
    have recu (y) (m : y∈G.kids u) :
        (G.dfs n y).Nodup ∧ ∀ x, x∈G.dfs n y ↔ T.valid x ∧ y∈T.anc x := by
      obtain ⟨vy,cy⟩ := (G.kid vu nu).mp m
      have e := T.depth_step y vy cy.1
      rw [cy.2] at e
      exact ih vy cy.1 (by omega)
    have sub (y) (m : y∈G.kids u) : G.dfs n y ⊆ branchVertices T u y := by
      intro x h
      obtain ⟨vx,anc⟩ := ((recu y m).2 x).mp h
      obtain ⟨vy,cy⟩ := (G.kid vu nu).mp m
      exact List.mem_filter.mpr ⟨vx,(in_limb vy cy vx).mpr anc⟩
    have tail (x) (m : x∈(G.kids u).flatMap (G.dfs n)) :
        T.valid x ∧ u∈T.anc x ∧ x≠u := by
      obtain ⟨y,my,mx⟩ := List.mem_flatMap.mp m
      obtain ⟨vx,h⟩ := List.mem_filter.mp (sub y my mx)
      obtain ⟨vy,cy⟩ := (G.kid vu nu).mp my
      obtain ⟨b,ne⟩ := below_back vu nu vy cy h
      exact ⟨vx,(back_anc vu nu vx).mp b,ne⟩
    rw [Adj.dfs]
    refine ⟨List.nodup_cons.mpr ⟨fun h => (tail _ h).2.2 rfl,
      (G.child_list vu).separate _ (fun _ m => (recu _ m).1) sub⟩,?_⟩
    intro x
    rw [List.mem_cons]
    constructor
    · rintro (rfl|m)
      · exact ⟨vu,T.anc_self _⟩
      exact ⟨(tail x m).1,(tail x m).2.1⟩
    · rintro ⟨vx,h⟩
      by_cases e : x=u
      · exact .inl e
      obtain ⟨y,my,a⟩ := G.next vu nu vx h e
      exact .inr (List.mem_flatMap.mpr ⟨y,my,((recu _ my).2 _).mpr ⟨vx,a⟩⟩)
#print axioms Adj.dfs_spec
end Scan
end P2775Temporal
