import CollectVertices
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def Adj.collect (G : Adj T) (A : Holes) : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | k+1,u,d => (if A u then [d] else []) ++
      (G.kids u).flatMap fun y => G.collect A k y (d+1)

theorem flat_transform (l : List Nat) (F : Nat → List Nat) (A : Holes) (f : Nat → Nat) :
    ((l.flatMap F).filter A).map f=l.flatMap fun y => ((F y).filter A).map f := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.flatMap_cons,List.filter_append,List.map_append,ih]
#print axioms flat_transform

theorem Adj.collect_spec (G : Adj T) (A : Holes) (d : Nat) (vu : T.valid u) (nu : u≠T.root)
    (room : T.vertices.length<T.dep u+n) :
    G.collect A n u d=((G.dfs n u).filter A).map (fun x => d+T.cutTree.distance u x) := by
  induction n generalizing u d with
  | zero => rfl
  | succ n ih =>
    have e : ((G.kids u).flatMap fun y => G.collect A n y (d+1)) =
        (((G.kids u).flatMap (G.dfs n)).filter A).map (fun x => d+T.cutTree.distance u x) := by
      rw [flat_transform]
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro y my
      obtain ⟨vy,cy⟩ := (G.kid vu nu).mp my
      have step := T.depth_step y vy cy.1
      rw [cy.2] at step
      have cap : T.vertices.length<T.dep y+n := by omega
      rw [ih _ vy cy.1 cap]
      apply List.map_congr_left
      intro x mx
      obtain ⟨vx,hx⟩ := ((G.dfs_spec vy cy.1 cap).2 x).mp (List.mem_filter.mp mx).1
      have dist : T.cutTree.distance u x=T.cutTree.distance y x+1 :=
        limb_true.mp ((in_limb vy cy vx).mpr hx)
      omega
    rw [Adj.collect,Adj.dfs,e]
    cases h : A u <;> simp [h,CutTree.distance,dist_diag]
#print axioms Adj.collect_spec
end Scan
end P2775Temporal
