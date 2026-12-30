import CollectDepth
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def Adj.sideDepths (G : Adj T) (A : Holes) (u : Nat) :=
  (G.kids u).flatMap fun y => G.collect A T.vertices.length y 1

theorem Adj.rear_perm (G : Adj T) (A : Holes) (vu : T.valid u) (nu : u≠T.root) :
    (G.collect A (T.vertices.length+1) u 0).Perm
      ((rearPoints T u A).map (T.cutTree.distance u)) := by
  have cap : T.vertices.length<T.dep u+(T.vertices.length+1) := by omega
  rw [G.collect_spec A 0 vu nu cap]
  simp only [Nat.zero_add]
  apply List.Perm.map
  obtain ⟨nd,spec⟩ := G.dfs_spec vu nu cap
  apply same_points (List.filter_sublist.nodup nd) (List.filter_sublist.nodup T.nd)
  intro x
  rw [List.mem_filter,spec,List.mem_filter,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨vx,h⟩,a⟩
    exact ⟨vx,a,(back_anc vu nu vx).mpr h⟩
  · rintro ⟨vx,a,h⟩
    exact ⟨⟨vx,(back_anc vu nu vx).mp h⟩,a⟩
#print axioms Adj.rear_perm

theorem Adj.base_perm (G : Adj T) (vs : T.valid s) (ns : s≠T.root) (ha : A s=true) :
    (G.sideDepths A s ++ [0]).Perm ((rearPoints T s A).map (T.cutTree.distance s)) := by
  have p := G.rear_perm A vs ns
  rw [Adj.collect,if_pos ha] at p
  exact List.perm_append_comm.trans p
#print axioms Adj.base_perm

theorem Adj.inner_perm (G : Adj T) (A : Holes) (vy : T.valid y) (cy : Child T.par T.root u y) :
    (G.sideDepths A y).Perm ((points T A (interior T u y)).map (T.cutTree.distance y)) := by
  have cap : T.vertices.length<T.dep y+(T.vertices.length+1) := by omega
  have e := G.collect_spec A 0 vy cy.1 cap
  obtain ⟨nd,h⟩ := G.dfs_spec vy cy.1 cap
  rw [Adj.dfs] at nd h
  obtain ⟨no,un⟩ := List.nodup_cons.mp nd
  let l := (G.kids y).flatMap (G.dfs T.vertices.length)
  have eq : G.sideDepths A y=(l.filter A).map (T.cutTree.distance y) := by
    rw [Adj.collect,Adj.dfs] at e
    cases b : A y <;> simpa [b,CutTree.distance,dist_diag,Adj.sideDepths,l] using e
  rw [eq]
  apply List.Perm.map
  apply same_points (List.filter_sublist.nodup un) (List.filter_sublist.nodup T.nd)
  intro x
  simp only [points,interior,minusRegion,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨m,a⟩
    obtain ⟨vx,anc⟩ := (h x).mp (.tail _ m)
    exact ⟨vx,a,(in_limb vy cy vx).mpr anc,by rintro rfl; exact no m⟩
  · rintro ⟨vx,a,b,ne⟩
    exact ⟨(List.mem_cons.mp ((h x).mpr ⟨vx,(in_limb vy cy vx).mp b⟩)).resolve_left ne,a⟩
#print axioms Adj.inner_perm
end Scan
end P2775Temporal
