import ChainScan
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {T : RootedTree} {s : Nat} {A : Holes} {W : World}

def Adj.countedTickets (G : Adj T) (s : Nat) (A : Holes) : Seed → List Ticket
  | .child y => G.tickets s A (.child y)
  | .probe y => G.tickets s A (.probe y)
  | .deep l u y =>
    let q := countChain A (l++[u])
    (G.vectors A u y).mScan q.blocked false false y (q.d+1) (2*(q.d+1)+q.cost)

theorem Adj.counted_eq (G : Adj T) (vs : T.valid s) (ns : s≠T.root) (A : Holes)
    {z : Seed} (m : z∈G.kept A s) : G.countedTickets s A z=G.tickets s A z := by
  have h := (first_only (G.seenKey A) [] ((G.seeds s).filter (probeGuard T s A))).1 m
  cases (G.cover vs ns z).mp (List.mem_filter.mp h).1 with
  | child | probe => rfl
  | @deep l u y a r d _ _ w _ =>
    have vv := P2775Tree.Walk.valid_vertices w vs
    have sub : ∀ x∈s::(l++[u]), T.valid x := by
      intro x mx
      apply vv
      simp at mx ⊢
      exact mx.imp_right (fun g => g.imp_right (fun j => Or.inl j))
    obtain ⟨b,c⟩ := chain_values A d sub
    have e := (chain_limits A (l++[u])).1
    rw [List.length_append,List.length_singleton] at e
    simp only [Adj.countedTickets,b,c,e,Adj.tickets]
#print axioms Adj.counted_eq

def Adj.countedEntries (G : Adj T) (s : Nat) (A : Holes) (B : Nat) :=
  let base := G.sideDepths A s ++ [0]
  let M := min ((G.sideDepths A s).length+1+2) ((rows T s A).map targets).sum+1
  readInit M ((directCalls base).filter (checkOffer M B (rows T s A) true) ++
    (G.kept A s).flatMap fun z => (G.countedTickets s A z).flatMap (G.process s A B))

theorem Adj.counted_entries (G : Adj T) (vs : T.valid s) (ns : s≠T.root) (A : Holes) (B : Nat) :
    G.countedEntries s A B=G.entries s A B := by
  dsimp only [Adj.countedEntries,Adj.entries]
  apply congrArg (readInit _)
  apply congrArg (List.append _)
  apply congrArg List.flatten
  apply List.map_congr_left
  intro z m
  rw [G.counted_eq vs ns A m]
#print axioms Adj.counted_entries

theorem Job.cpp_step (j : Job T W) (fuel : Nat) (p : Trials) (s : Phase) (loc : Locations) :
    j.cppPlay (fuel+1) p s loc=
    let n := T.vertices.length
    let rs := rows T W.robot W.holes
    let B := phaseBudget n s
    let init := j.adj.countedEntries W.robot W.holes B
    let e := (treePlan j.va j.vs j.ns).exec n (rs.map targets).sum (rs.map holes).sum p init B loc
    let r := e.result
    if bestCost r.2<infCost ∨ r.1=infCost then
      Report.mk [e.bill] (resultOf (T.dep W.robot) r.2) e.loc
    else
      let next := j.cppPlay fuel (updateTrials p B r.1) (nextPhase n r.1) e.loc
      Report.mk (e.bill::next.bills) next.answer next.loc := by
  rw [Job.cppPlay]
  simp only [j.adj.counted_entries j.vs j.ns]
#print axioms Job.cpp_step

theorem final_add_safe (d : Nat) (h : d<1000) (fees : List Nat) :
    let a : Int := if bestCost fees<infCost then (bestCost fees:Int)+d else -1
    (-1:Int)≤a ∧ a≤1000000998 ∧
    (a= -1 ↔ resultOf d fees=none) ∧
    (∀ k : Nat, a=k ↔ resultOf d fees=some k) := by
  unfold resultOf
  dsimp only
  split <;> simp [infCost] at * <;> repeat' first | omega | constructor | intro
#print axioms final_add_safe
end Scan
end P2775Temporal
