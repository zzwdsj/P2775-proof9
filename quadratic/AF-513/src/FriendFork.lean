import DeepReach
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

-- For a leaf or a depleted fuel bound charge a valid fork with no children.
structure FriendFork (T : RootedTree) where
  path : List Nat
  node : Nat
  ys : List Nat

def Adj.firstFork (G : Adj T) : Nat → List Nat → Nat → FriendFork T
  | 0,l,u => ⟨l,u,[]⟩
  | k+1,l,u => match G.kids u with
    | [v] => G.firstFork k (l++[u]) v
    | ys => ⟨l,u,ys⟩

theorem Adj.follow_eq (G : Adj T) (n : Nat) (l : List Nat) (u : Nat) :
    let f := G.firstFork n l u
    G.follow n l u = f.ys.map (.deep f.path f.node) := by
  induction n generalizing l u with
  | zero => rfl
  | succ k ih =>
    simp only [follow,firstFork]
    cases e : G.kids u with
    | nil => simp
    | cons v ys =>
      cases ys with
      | nil => simpa using ih (l++[u]) v
      | cons => simp
#print axioms Adj.follow_eq

theorem Adj.firstFork_ok (G : Adj T) {n : Nat} {l tail : List Nat}
    (vs : T.valid s) (vu : T.valid u) (d : Deep T s l u)
    (w : P2775Trace.Walk T.cutTree.edge s (l++[u]) u)
    (head : l++[u]=a::tail) :
    let f := G.firstFork n l u
    ChildList T f.node f.ys ∧
      ∀ y∈f.ys, branchVertices T f.node y ⊆ branchVertices T s a := by
  induction n generalizing l u tail with
  | zero => simp only [firstFork]; exact ⟨⟨vu,.nil,by simp⟩,by simp⟩
  | succ k ih =>
    have nu := deep_nonroot d
    have stop : ChildList T u (G.kids u) ∧
        ∀ y∈G.kids u, branchVertices T u y ⊆ branchVertices T s a := by
      refine ⟨G.child_list vu,?_⟩
      intro y my
      obtain ⟨vy,cy⟩ := (G.kid vu nu).mp my
      have ww := P2775Tree.Walk.join w
        (P2775Trace.Walk.cons (child_edge T vu vy cy) (.nil _))
      apply deep_inside (path:=tail++[y]) d _ _ cy
      ·
        simpa using P2775Tree.Walk.valid_vertices ww vs
      · simpa using congrArg (fun z => z++[y]) head
    rw [firstFork]
    split
    · rename_i v hv
      have mv : v∈G.kids u := by simp [hv]
      obtain ⟨vv,cv⟩ := (G.kid vu nu).mp mv
      exact ih (tail:=tail++[v]) vv
        (.next d cv (mt (G.fork_iff vu nu mv).mp (by simp [hv])))
        (P2775Tree.Walk.join w (.cons (child_edge T vu vv cv) (.nil _)))
        (by rw [head]; rfl)
    · exact stop
#print axioms Adj.firstFork_ok
end Scan
end P2775Temporal
