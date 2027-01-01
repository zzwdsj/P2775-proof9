import RunDriver
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {s u v k : Nat}

-- One rear scan per child at s. A leaf contributes zero children and zero m visits.
def Adj.locate (G : Adj T) : Nat → Nat → Nat × List Nat
  | 0,u => (u,[])
  | k+1,u => match G.kids u with
    | [v] => G.locate k v
    | ys => (u,ys)

theorem Adj.locate_follow (G : Adj T) (k u : Nat) (l : List Nat) :
    ∃ path, G.follow k l u=(G.locate k u).2.map (.deep path (G.locate k u).1) := by
  induction k generalizing u l with
  | zero => exact ⟨l,rfl⟩
  | succ k ih =>
    cases e : G.kids u with
    | nil => exact ⟨l,by simp [Adj.follow,Adj.locate,e]⟩
    | cons v vs =>
      cases vs with
      | nil => simpa [Adj.follow,Adj.locate,e] using ih v (l++[u])
      | cons w ws => exact ⟨l,by simp [Adj.follow,Adj.locate,e]⟩
#print axioms Adj.locate_follow

theorem nested_branch (vu : T.valid u) (cu : Child T.par T.root s u)
    (vv : T.valid v) (cv : Child T.par T.root u v) :
    branchVertices T u v ⊆ branchVertices T s u := by
  intro x m
  obtain ⟨vx,h⟩ := List.mem_filter.mp m
  have a := (in_limb vv cv vx).mp h
  refine List.mem_filter.mpr ⟨vx,(in_limb vu cu vx).mpr ?_⟩
  apply (ancestor_properties T vx v a).2.2.2.subset
  rw [T.anc_step vv cv.1,cv.2]
  exact .tail _ (T.anc_self _)
#print axioms nested_branch

theorem Adj.locate_spec (G : Adj T) (k : Nat) (vu : T.valid u)
    (cu : Child T.par T.root s u) :
    let out := G.locate k u
    ChildList T out.1 out.2 ∧
    ∀ y∈out.2, branchVertices T out.1 y ⊆ branchVertices T s u := by
  induction k generalizing s u with
  | zero => exact ⟨⟨vu,.nil,by simp [Adj.locate]⟩,by simp [Adj.locate]⟩
  | succ k ih =>
    have whole : ChildList T u (G.kids u) ∧
        ∀ y∈G.kids u, branchVertices T u y ⊆ branchVertices T s u := by
      refine ⟨G.child_list vu,?_⟩
      intro y m
      obtain ⟨vy,cy⟩ := (G.kid vu cu.1).mp m
      exact nested_branch vu cu vy cy
    cases e : G.kids u with
    | nil => simpa [Adj.locate,e] using whole
    | cons v vs =>
      cases vs with
      | cons => simpa [Adj.locate,e] using whole
      | nil =>
        obtain ⟨vv,cv⟩ := (G.kid vu cu.1 (y:=v)).mp (by simp [e])
        obtain ⟨g,h⟩ := ih vv cv
        simp only [Adj.locate,e]
        exact ⟨g,fun y m _ b => nested_branch vu cu vv cv (h y m b)⟩
#print axioms Adj.locate_spec

def Adj.rearScan (G : Adj T) (a : Nat) := G.locate (T.vertices.length+1-T.dep a) a

theorem Adj.scanned (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (a : Nat) (m : a∈G.kids s) :
    let out := G.rearScan a
    ChildList T out.1 out.2 ∧
    ∀ y∈out.2, branchVertices T out.1 y ⊆ branchVertices T s a := by
  obtain ⟨va,ca⟩ := (G.kid vs ns).mp m
  exact G.locate_spec _ va ca
#print axioms Adj.scanned
end Scan
end P2775Temporal
