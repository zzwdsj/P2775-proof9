import DepthAdjust
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

theorem Adj.degree (G : Adj T) (vu : T.valid u) (nu : u≠T.root) :
    (G.g u).Perm (T.par u::G.kids u) := by
  have no : T.par u∉G.kids u := by simp [Adj.kids]
  apply same_points (G.nd _ vu) (List.nodup_cons.mpr ⟨no,(G.child_list vu).nd⟩)
  intro z
  simp only [List.mem_cons,Adj.kids,List.mem_filter,bne_iff_ne]
  by_cases e : z=T.par u
  · subst z
    have m := (G.edges _ vu _).mpr ⟨vu,T.parent_mem u vu nu,.inl ⟨nu,rfl⟩⟩
    simp [m]
  simp [e]
#print axioms Adj.degree

theorem Adj.fork_iff (G : Adj T) (vu : T.valid u) (nu : u≠T.root) (my : y∈G.kids u) :
    ForkAt T u y ↔ 2≤(G.kids u).length := by
  constructor
  · rintro ⟨z,vz,cz,ne⟩
    have mz := (G.kid vu nu).mpr ⟨vz,cz⟩
    exact distinct_length (l:=[z,y]) (by simp [ne]) (by simp [my,mz])
  · intro big
    apply Classical.byContradiction
    intro no
    have sub : G.kids u ⊆ [y] := by
      intro z mz
      obtain ⟨vz,cz⟩ := (G.kid vu nu).mp mz
      exact List.mem_singleton.mpr (Classical.byContradiction fun ne => no ⟨z,vz,cz,ne⟩)
    have := distinct_length (G.child_list vu).nd sub
    simp at this
    omega
#print axioms Adj.fork_iff

theorem Adj.all_fork (G : Adj T) (vu : T.valid u) (nu : u≠T.root) :
    (∀ b, ForkAt T u b) ↔ 2≤(G.kids u).length := by
  constructor
  · intro h
    obtain ⟨y,vy,cy,_⟩ := h u
    exact (G.fork_iff vu nu ((G.kid vu nu).mpr ⟨vy,cy⟩)).mp (h y)
  · intro big b
    by_cases m : b∈G.kids u
    · exact (G.fork_iff vu nu m).mpr big
    obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil _ (show G.kids u≠[] by
      intro e; rw [e] at big; simp at big)
    obtain ⟨vz,cz⟩ := (G.kid vu nu).mp mz
    exact ⟨z,vz,cz,by rintro rfl; contradiction⟩
#print axioms Adj.all_fork
end Scan
end P2775Temporal
