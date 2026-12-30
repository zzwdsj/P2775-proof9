import BaseCollect
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def Adj.peers (G : Adj T) (u y : Nat) := (G.kids u).filter (· != y)
def Adj.peerDepths (G : Adj T) (A : Holes) (u y : Nat) :=
  (G.peers u y).flatMap fun z => G.collect A T.vertices.length z 1

theorem Adj.peer_vertices (G : Adj T) (vu : T.valid u) (nu : u≠T.root)
    (my : y∈G.kids u) :
    ((G.peers u y).flatMap (G.dfs T.vertices.length)).Perm
      (T.vertices.filter (siblings T u y)) := by
  have kids := G.child_list vu
  have spec (z) (mz : z∈G.kids u) (x) :
      x∈G.dfs T.vertices.length z ↔ T.valid x ∧ limb T u z x=true := by
    obtain ⟨vz,cz⟩ := (G.kid vu nu).mp mz
    have := T.depth_step z vz cz.1
    rw [(G.dfs_spec vz cz.1 (n:=T.vertices.length) (by omega)).2]
    exact and_congr_right fun vx => (in_limb vz cz vx).symm
  have peer : ChildList T u (G.peers u y) :=
    ⟨vu,List.filter_sublist.nodup kids.nd,fun _ m => kids.edge _ (List.mem_filter.mp m).1⟩
  apply same_points (peer.separate _ ?_ ?_) (List.filter_sublist.nodup T.nd)
  · intro x
    simp only [List.mem_flatMap,Adj.peers,List.mem_filter,bne_iff_ne,siblings,peer0,
      minusRegion,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne]
    constructor
    · rintro ⟨z,⟨mz,ne⟩,m⟩
      obtain ⟨vx,h⟩ := (spec z mz x).mp m
      obtain ⟨vz,cz⟩ := (G.kid vu nu).mp mz
      have ey := kids.edge y my
      have dis := branch_disjoint T.cutTree.compatible (kids.edge z mz).2.2 ey.2.2
        (sep_valid (T:=T.cutTree) vz ey.2.1 ne) x (limb_true.mp h)
      exact ⟨vx,below_back vu nu vz cz h,Bool.eq_false_iff.mpr (mt limb_true.mp dis)⟩
    · rintro ⟨vx,⟨b,ne⟩,no⟩
      obtain ⟨z,mz,h⟩ := G.next vu nu vx ((back_anc vu nu vx).mp b) ne
      obtain ⟨vz,cz⟩ := (G.kid vu nu).mp mz
      have l := (in_limb vz cz vx).mpr h
      exact ⟨z,⟨mz,by rintro rfl; exact Bool.noConfusion (no.symm.trans l)⟩,(spec z mz x).mpr ⟨vx,l⟩⟩
  · intro z m
    obtain ⟨vz,cz⟩ := (G.kid vu nu).mp (List.mem_filter.mp m).1
    have := T.depth_step z vz cz.1
    exact (G.dfs_spec vz cz.1 (by omega)).1
  · intro z m x h
    exact List.mem_filter.mpr ((spec z (List.mem_filter.mp m).1 x).mp h)
#print axioms Adj.peer_vertices

theorem Adj.peer_perm (G : Adj T) (A : Holes) (vu : T.valid u) (nu : u≠T.root)
    (my : y∈G.kids u) : (G.peerDepths A u y).Perm
      ((points T A (siblings T u y)).map (T.cutTree.distance u)) := by
  have perm := ((G.peer_vertices vu nu my).filter A).map (T.cutTree.distance u)
  rw [flat_transform,List.filter_filter] at perm
  refine List.Perm.trans (List.Perm.of_eq ?_) perm
  unfold Adj.peerDepths
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro z m
  obtain ⟨vz,cz⟩ := (G.kid vu nu).mp (List.mem_filter.mp m).1
  have := T.depth_step z vz cz.1
  have room : T.vertices.length<T.dep z+T.vertices.length := by omega
  rw [G.collect_spec A 1 vz cz.1 room]
  apply List.map_congr_left
  intro x mx
  obtain ⟨vx,hx⟩ := ((G.dfs_spec vz cz.1 room).2 x).mp (List.mem_filter.mp mx).1
  have d : T.cutTree.distance u x=T.cutTree.distance z x+1 :=
    limb_true.mp ((in_limb vz cz vx).mpr hx)
  omega
#print axioms Adj.peer_perm
end Scan
end P2775Temporal
