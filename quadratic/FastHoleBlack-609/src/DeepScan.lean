import ForkDegree
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def Adj.follow (G : Adj T) : Nat → List Nat → Nat → List Seed
  | 0,_,_ => []
  | k+1,l,u => if 2≤(G.kids u).length then (G.kids u).map (.deep l u)
      else (G.kids u).flatMap (G.follow k (l++[u]))

def Adj.deepSeeds (G : Adj T) (s : Nat) :=
  (G.kids s).flatMap fun u => G.follow (T.vertices.length+1-T.dep u) [] u

theorem Adj.follow_sound (G : Adj T) {l : List Nat} {z : Seed}
    (vu : T.valid u) (nu : u≠T.root) (d : Deep T s l u)
    (path : P2775Trace.Walk T.cutTree.edge s (l++[u]) u)
    (m : z∈G.follow n l u) : Eligible T s z := by
  induction n generalizing l u with
  | zero => simp [Adj.follow] at m
  | succ k ih =>
    rw [Adj.follow] at m
    split at m
    · rename_i big
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      obtain ⟨vy,cy⟩ := (G.kid vu nu).mp my
      have w := P2775Tree.Walk.join path
        (P2775Trace.Walk.cons (child_edge T vu vy cy) (.nil _))
      have head : ∃ a r, l++[u,y]=a::r := by cases l <;> simp
      obtain ⟨a,r,e⟩ := head
      exact .deep d ((G.fork_iff vu nu my).mpr big) cy (by simpa using w) e
    · rename_i small
      obtain ⟨v,mv,h⟩ := List.mem_flatMap.mp m
      obtain ⟨vv,cv⟩ := (G.kid vu nu).mp mv
      exact ih vv cv.1 (.next d cv (mt (G.fork_iff vu nu mv).mp small))
        (P2775Tree.Walk.join path (.cons (child_edge T vu vv cv) (.nil _))) h
#print axioms Adj.follow_sound

theorem Adj.deep_sound (G : Adj T) (vs : T.valid s) (ns : s≠T.root) {z : Seed}
    (m : z∈G.deepSeeds s) : Eligible T s z := by
  obtain ⟨u,mu,h⟩ := List.mem_flatMap.mp m
  obtain ⟨vu,cu⟩ := (G.kid vs ns).mp mu
  exact G.follow_sound vu cu.1 (.first ns cu) (.cons (child_edge T vs vu cu) (.nil _)) h
#print axioms Adj.deep_sound
end Scan
end P2775Temporal
