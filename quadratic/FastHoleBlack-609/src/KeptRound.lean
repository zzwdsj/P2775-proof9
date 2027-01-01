import ProbeGuard
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}
variable {x y v n : Nat} {A : Holes}

theorem Adj.kept_offers (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (B : Nat) (base : List Nat) :
    pricesOf (offerCalls T s A B base ((G.kept A s).flatMap (expandSeed T s A))) =
    pricesOf (offerCalls T s A B base ((G.seeds s).flatMap (expandSeed T s A))) := by
  funext t c
  apply propext
  simp only [pricesOf,offerCalls,List.mem_append,List.mem_filter,List.flatMap_assoc]
  apply or_congr Iff.rfl
  exact ⟨fun h => ⟨(G.kept_spec vs ns va ha B t c h.2).mp h.1,h.2⟩,
    fun h => ⟨(G.kept_spec vs ns va ha B t c h.2).mpr h.1,h.2⟩⟩
#print axioms Adj.kept_offers

def Adj.start (G : Adj T) (s : Nat) (A : Holes) (B : Nat) :=
  startCalls T s A B (G.sideDepths A s ++ [0]) (G.kept A s)

theorem Adj.start_spec (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hi : T.vertices.length<1000) (B : Nat) :
    pricesOf (G.start s A B)=cheapest (entriesFor T s A B (DirectPrice T s A)) := by
  apply init_ready vs ns va ha hi
  rw [G.kept_offers vs ns va ha]
  exact offer_spec vs ns va ha hi B (G.base_perm vs ns ha) (seed_calls A (G.cover vs ns))
#print axioms Adj.start_spec

theorem Adj.stop (G : Adj T) {W : World} (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (hi : T.vertices.length<1000) (policy : Policy) (B : Nat) :
    let res := (treePlan va vs ns).run policy (G.start W.robot W.holes B) B
    (bestCost res.2<infCost ∨ res.1=infCost) →
    Optimal T W (resultOf (T.dep W.robot) res.2) :=
  stop_optimal vs ns va ha hi _ policy _ (G.start_spec vs ns va ha hi B)
#print axioms Adj.stop
end Scan
end P2775Temporal
