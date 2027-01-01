import ForkLoop
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {s : Nat} {A : Holes}

def Adj.process (G : Adj T) (s : Nat) (A : Holes) (B : Nat) (x : Ticket) : Calls :=
  if x.1>B then [] else G.paymentsFor s A B x.2

theorem Adj.process_spec (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (B : Nat)
    {z : Seed} (mz : z∈G.seeds s) :
    (G.tickets s A z).flatMap (G.process s A B)=
      (seedOutput T s A z).filter (checkOffer (initWidth T s A) B (rows T s A) false) := by
  rw [seedOutput,flat_filter,← G.ticket_map vs ns A mz,List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x m
  have a : x.2∈expandSeed T s A z := by
    rw [← G.ticket_map vs ns A mz]
    exact List.mem_map.mpr ⟨_,m,rfl⟩
  have f := (seed_calls A (G.cover vs ns) x.2).mp (List.mem_flatMap.mpr ⟨z,mz,a⟩)
  dsimp only [Function.comp_def,Adj.process]
  split
  · rename_i h
    exact (pay_over (Nat.lt_of_lt_of_le h (G.ticket_bound z x m))).symm
  exact G.payments_spec vs ns va ha B x.2 f
#print axioms Adj.process_spec

def Adj.entries (G : Adj T) (s : Nat) (A : Holes) (B : Nat) :=
  let base := G.sideDepths A s ++ [0]
  let M := min ((G.sideDepths A s).length+1+2) ((rows T s A).map targets).sum+1
  readInit M ((directCalls base).filter (checkOffer M B (rows T s A) true) ++
    (G.kept A s).flatMap fun z => (G.tickets s A z).flatMap (G.process s A B))

theorem Adj.entries_eq (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (B : Nat) :
    G.entries s A B=G.start s A B := by
  have e := (G.base_perm vs ns ha).length_eq
  rw [List.length_append,List.length_map] at e
  change (G.sideDepths A s).length+1=(rearPoints T s A).length at e
  simp only [Adj.entries,Adj.start,startCalls,offerCalls,e,initWidth,List.flatMap_assoc]
  apply congrArg (readInit _)
  apply congrArg (List.append _)
  rw [flat_filter]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro z m
  have u := (first_only (G.seenKey A) [] ((G.seeds s).filter (probeGuard T s A))).1 m
  exact G.process_spec vs ns va ha B (List.mem_filter.mp u).1
#print axioms Adj.entries_eq

theorem Adj.entries_spec (G : Adj T) (vs : T.valid s) (ns : s≠T.root)
    (va : ValidHoles T.cutTree A) (ha : A s=true) (hi : T.vertices.length<1000) (B : Nat) :
    pricesOf (G.entries s A B)=cheapest (entriesFor T s A B (DirectPrice T s A)) := by
  rw [G.entries_eq vs ns va ha]
  exact G.start_spec vs ns va ha hi B
#print axioms Adj.entries_spec
end Scan
end P2775Temporal
