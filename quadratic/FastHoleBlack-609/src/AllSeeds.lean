import DeepReach
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def Adj.seeds (G : Adj T) (s : Nat) :=
  (if 3≤(G.g s).length then (G.kids s).map Seed.child ++
    (if T.par s≠T.root then (G.kids s).map Seed.probe else []) else []) ++ G.deepSeeds s

theorem Adj.cover (G : Adj T) (vs : T.valid s) (ns : s≠T.root) (z : Seed) :
    z∈G.seeds s ↔ Eligible T s z := by
  have deg := (G.degree vs ns).length_eq
  rw [List.length_cons] at deg
  rw [Adj.seeds,List.mem_append]
  constructor
  · rintro (m|m)
    · split at m
      · rename_i hi
        have f := (G.all_fork vs ns).mpr (by omega)
        rcases List.mem_append.mp m with h|h
        · obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
          obtain ⟨vy,cy⟩ := (G.kid vs ns).mp my
          exact .child vy (f _) cy
        · split at h
          · rename_i np
            obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
            obtain ⟨vy,cy⟩ := (G.kid vs ns).mp my
            exact .probe vy np f cy
          simp at h
      simp at m
    exact G.deep_sound vs ns m
  · intro h
    cases h with
    | child vy f cy =>
      have m := (G.kid vs ns).mpr ⟨vy,cy⟩
      have := (G.fork_iff vs ns m).mp f
      rw [if_pos (by omega)]
      exact .inl (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    | probe vy np f cy =>
      have := (G.all_fork vs ns).mp f
      rw [if_pos (by omega),if_pos np]
      exact .inl (List.mem_append_right _ (List.mem_map.mpr
        ⟨_,(G.kid vs ns).mpr ⟨vy,cy⟩,rfl⟩))
    | deep d f cy w _ => exact .inr (G.deep_complete vs d f cy w)
#print axioms Adj.cover

theorem Adj.unlimited (G : Adj T) {W : World} (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (hi : T.vertices.length<1000) :
    let L := startCalls T W.robot W.holes infCost
      (G.sideDepths W.holes W.robot ++ [0]) (G.seeds W.robot)
    let res := (treePlan va vs ns).run (fun _ _ _ b => b) L infCost
    Optimal T W (resultOf (T.dep W.robot) res.2) :=
  unlimited_round vs ns va ha hi (G.base_perm vs ns ha) (G.cover vs ns)
#print axioms Adj.unlimited
end Scan
end P2775Temporal
