import SideRoots
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u i x y z n : Nat} {A : Holes}

def collectAt (g : Nat → List Nat) (A : Holes) : Nat → Nat → Nat → Nat → List Nat
  | 0,_,_,_ => []
  | k+1,u,p,d => (if A u then [d] else []) ++
      ((g u).filter (· != p)).flatMap fun v => collectAt g A k v u (d+1)

theorem Adj.collect_at (G : Adj T) (A : Holes) (k d : Nat) (vu : T.valid u) (nu : u≠T.root) :
    collectAt G.g A k u (T.par u) d=G.collect A k u d := by
  induction k generalizing u d with
  | zero => rfl
  | succ k ih =>
    rw [collectAt,Adj.collect]
    apply congrArg (List.append _)
    apply congrArg List.flatten
    apply List.map_congr_left
    intro y m
    obtain ⟨vy,cy⟩ := (G.kid vu nu).mp m
    have a := ih (d+1) vy cy.1
    rwa [cy.2] at a
#print axioms Adj.collect_at

def atSide (T : RootedTree) (s i x : Nat) :=
  decide (level T s x=i ∧ x≠ascent T s i)

theorem Adj.side_vertices (G : Adj T) (vs : T.valid s) (hi : i≤T.dep s) :
    let zs := sideRoots G.g (ascent T s) (T.dep s) i
    (zs.flatMap (G.dfs T.vertices.length)).Perm (T.vertices.filter (atSide T s i)) := by
  intro zs
  have vu := (ascent_level vs hi).1
  have kids : ChildList T (ascent T s i) zs :=
    ⟨vu,List.filter_sublist.nodup (G.nd _ vu),fun _ m =>
      rooted_edge_to_cut T ((G.edges _ vu _).mp (List.mem_filter.mp m).1)⟩
  have part (z) (m : z∈zs) : (G.dfs T.vertices.length z).Nodup ∧
      ∀ x, x∈G.dfs T.vertices.length z ↔ T.valid x ∧ Inside T (ascent T s i) z x := by
    obtain ⟨vz,cz⟩ := G.side_child vs hi m
    have := T.depth_step z vz cz.1
    obtain ⟨nd,a⟩ := G.dfs_spec (n:=T.vertices.length) vz cz.1 (by omega)
    refine ⟨nd,fun x => (a x).trans (and_congr_right fun vx => ?_)⟩
    rw [← in_limb vz cz vx,limb_true]
  apply same_points (kids.separate _ (fun z m => (part z m).1) ?_) (List.filter_sublist.nodup T.nd)
  · intro x
    rw [List.mem_flatMap,List.mem_filter,atSide,decide_eq_true_eq]
    constructor
    · rintro ⟨z,m,h⟩
      obtain ⟨vx,b⟩ := ((part z m).2 x).mp h
      exact ⟨vx,(G.side_iff vs hi vx).mp ⟨z,m,b⟩⟩
    rintro ⟨vx,h⟩
    obtain ⟨z,m,b⟩ := (G.side_iff vs hi vx).mpr h
    exact ⟨z,m,((part z m).2 x).mpr ⟨vx,b⟩⟩
  intro z m x a
  obtain ⟨vx,b⟩ := ((part z m).2 x).mp a
  exact List.mem_filter.mpr ⟨vx,limb_true.mpr b⟩
#print axioms Adj.side_vertices

def sideArray (g : Nat → List Nat) (line : Nat → Nat) (n D i : Nat) (A : Holes) :=
  (sideRoots g line D i).flatMap fun z => collectAt g A n z (line i) 1

theorem Adj.side_perm (G : Adj T) (vs : T.valid s) (hi : i≤T.dep s) (A : Holes) :
    (sideArray G.g (ascent T s) T.vertices.length (T.dep s) i A).Perm
      ((T.vertices.filter fun x => A x && atSide T s i x).map (radial T s)) := by
  have p := ((G.side_vertices vs hi).filter A).map (radial T s)
  rw [flat_transform,List.filter_filter] at p
  refine List.Perm.trans (List.Perm.of_eq ?_) p
  apply congrArg List.flatten
  apply List.map_congr_left
  intro z m
  obtain ⟨vz,cz⟩ := G.side_child vs hi m
  have := T.depth_step z vz cz.1
  have room : T.vertices.length<T.dep z+T.vertices.length := by omega
  have q := G.collect_at A T.vertices.length 1 vz cz.1
  rw [cz.2,G.collect_spec A 1 vz cz.1 room] at q
  rw [q]
  apply List.map_congr_left
  intro x h
  obtain ⟨vx,a⟩ := ((G.dfs_spec vz cz.1 room).2 x).mp (List.mem_filter.mp h).1
  have b := limb_true.mp ((in_limb vz cz vx).mpr a)
  have e := ((G.side_iff vs hi vx).mp ⟨z,m,b⟩).1
  unfold radial
  rw [e,Nat.add_comm]
  exact Eq.symm b
#print axioms Adj.side_perm
end Scan
end P2775Temporal
