import AllSeeds
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

def Adj.signature (G : Adj T) (A : Holes) (y : Nat) :=
  (A y, ordered (G.sideDepths (fun z => !A z) y), ordered (G.sideDepths A y))

theorem Adj.whole (G : Adj T) (A : Holes) (vy : T.valid y) (ny : y≠T.root) :
    G.collect A T.vertices.length y 1 =
      (if A y then [1] else []) ++ (G.sideDepths A y).map (·+1) := by
  have step := T.depth_step y vy ny
  have small : T.vertices.length<T.dep y+T.vertices.length := by omega
  have big : T.vertices.length<T.dep y+(T.vertices.length+1) := by omega
  have permEq : G.dfs T.vertices.length y=G.dfs (T.vertices.length+1) y := by
    suffices ∀ k j z, T.valid z → z≠T.root → T.vertices.length<T.dep z+k →
        T.vertices.length<T.dep z+j → G.dfs k z=G.dfs j z from this _ _ _ vy ny small big
    intro k
    induction k with
    | zero => intro j z vz nz a b; have := depth_size vz; omega
    | succ k ih =>
      intro j z vz nz a b
      cases j with
      | zero => have := depth_size vz; omega
      | succ j =>
        rw [Adj.dfs,Adj.dfs,List.flatMap_def,List.flatMap_def]
        congr 2
        apply List.map_congr_left
        intro w mw
        obtain ⟨vw,cw⟩ := (G.kid vz nz).mp mw
        have := T.depth_step w vw cw.1
        rw [cw.2] at this
        exact ih _ _ vw cw.1 (by omega) (by omega)
  have e := G.collect_spec A 0 vy ny big
  rw [G.collect_spec A 1 vy ny small,permEq]
  have inc := congrArg (List.map (·+1)) e
  rw [Adj.collect] at inc
  cases b : A y <;> simpa [b,Adj.sideDepths,List.map_map,Function.comp_def,Nat.add_comm 1] using inc.symm
#print axioms Adj.whole
end Scan
end P2775Temporal
