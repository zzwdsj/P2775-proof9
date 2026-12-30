import SeedCalls
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u a : Nat} {xs : List Nat}

def startCalls (T : RootedTree) (s : Nat) (A : Holes) (B : Nat)
    (base : List Nat) (seeds : List Seed) :=
  readInit (initWidth T s A)
    (offerCalls T s A B base (seeds.flatMap (expandSeed T s A)))

theorem seed_round {W : World} {base : List Nat} {seeds : List Seed}
    (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (hi : T.vertices.length<1000) (policy : Policy) (B : Nat)
    (perm : base.Perm ((rearPoints T W.robot W.holes).map (T.cutTree.distance W.robot)))
    (cover : ∀ z, z∈seeds ↔ Eligible T W.robot z) :
    let L := startCalls T W.robot W.holes B base seeds
    let res := (treePlan va vs ns).run policy L B
    (bestCost res.2<infCost ∨ res.1=infCost) →
    Optimal T W (resultOf (T.dep W.robot) res.2) :=
  stop_optimal vs ns va ha hi _ policy _
    (init_ready vs ns va ha hi (offer_spec vs ns va ha hi B perm (seed_calls _ cover)))
#print axioms seed_round

theorem unlimited_round {W : World} {base : List Nat} {seeds : List Seed}
    (vs : T.valid W.robot) (ns : W.robot≠T.root)
    (va : ValidHoles T.cutTree W.holes) (ha : W.holes W.robot=true)
    (hi : T.vertices.length<1000)
    (perm : base.Perm ((rearPoints T W.robot W.holes).map (T.cutTree.distance W.robot)))
    (cover : ∀ z, z∈seeds ↔ Eligible T W.robot z) :
    let L := startCalls T W.robot W.holes infCost base seeds
    let res := (treePlan va vs ns).run (fun _ _ _ b => b) L infCost
    Optimal T W (resultOf (T.dep W.robot) res.2) := by
  have same {rs : List Layer} (p : LoopPlan rs) (L : Calls) :
      (p.run (fun _ _ _ b => b) L infCost).1=infCost := by
    induction p generalizing L with
    | last => rfl
    | station _ _ _ ih => exact ih _
    | chain _ _ _ _ ih => simp only [LoopPlan.run,Nat.lt_irrefl,if_false]; exact ih _
  exact seed_round vs ns va ha hi _ infCost perm cover (.inr (same _ _))
#print axioms unlimited_round
end Scan
end P2775Temporal
