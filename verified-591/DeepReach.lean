import DeepScan
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

theorem deep_nonroot {l : List Nat} (d : Deep T s l u) : u≠T.root := by
  cases d with
  | first _ c => exact c.1
  | next _ c _ => exact c.1
#print axioms deep_nonroot

theorem Adj.reach (G : Adj T) (vs : T.valid s) {l : List Nat} (d : Deep T s l u)
    (vu : T.valid u) :
    G.follow (T.vertices.length+1-T.dep u) l u ⊆ G.deepSeeds s := by
  induction d with
  | first ns c =>
    intro z m
    exact List.mem_flatMap.mpr ⟨_,(G.kid vs ns).mpr ⟨vu,c⟩,m⟩
  | @next l u v prev cv nf ih =>
    have valid : T.valid u := cv.2 ▸ T.parent_mem v vu cv.1
    have nu := deep_nonroot prev
    have kid := (G.kid valid nu).mpr ⟨vu,cv⟩
    have small := mt (G.fork_iff valid nu kid).mpr nf
    have dep := T.depth_step v vu cv.1
    rw [cv.2] at dep
    have := depth_size vu
    intro z m
    apply ih valid
    rw [show T.vertices.length+1-T.dep u=T.vertices.length+1-T.dep v+1 by omega,
        Adj.follow,if_neg small]
    exact List.mem_flatMap.mpr ⟨v,kid,m⟩
#print axioms Adj.reach

theorem Adj.deep_complete (G : Adj T) (vs : T.valid s) {l : List Nat}
    (d : Deep T s l u) (fork : ForkAt T u y) (cy : Child T.par T.root u y)
    (w : P2775Trace.Walk T.cutTree.edge s (l++[u,y]) y) :
    Seed.deep l u y∈G.deepSeeds s := by
  have valid := P2775Tree.Walk.valid_vertices w vs
  have vu := valid u (by simp)
  have vy := valid y (by simp)
  have nu := deep_nonroot d
  have kid := (G.kid vu nu).mpr ⟨vy,cy⟩
  have big := (G.fork_iff vu nu kid).mp fork
  have := depth_size vu
  apply G.reach vs d vu
  rw [show T.vertices.length+1-T.dep u=T.vertices.length-T.dep u+1 by omega,
    Adj.follow,if_pos big]
  exact List.mem_map.mpr ⟨y,kid,rfl⟩
#print axioms Adj.deep_complete
end Scan
end P2775Temporal
