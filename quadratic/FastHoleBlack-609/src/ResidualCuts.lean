import DirectLocked
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s w y n u a x i j : Nat} {A B : Holes} {p : PairList Nat}

def residual (T : RootedTree) (l : List Nat) :=
  dist ((otherEdges T l).map T.safeSide)

theorem Delta.residual_cost (h : Delta A B p) (va : ValidHoles T.cutTree A)
    (vb : ValidHoles T.cutTree B) (fee : cost T.cutTree.distance p = totalBill T A B)
    (l : List Nat) : cost (residual T l) p = innerBill T A B l := by
  have dir : ∀ R∈T.safeCuts, Directed R p := fun _ mem =>
    h.directed (T:=T) (fun q hq => Nat.le_trans (Nat.le_of_eq fee) (hq.tree_bill va vb)) mem
  suffices aux : ∀ L : List Region, L ⊆ T.safeCuts →
      cost (dist L) p = (L.map (cutBill T A B)).sum by
    have sub : (otherEdges T l).map T.safeSide ⊆ T.safeCuts :=
      List.map_subset _ (fun _ hz => (List.mem_filter.mp hz).1)
    simpa only [residual,innerBill,edgeBill,List.map_map,Function.comp_def] using aux _ sub
  intro L
  induction L with
  | nil =>
    clear dir h fee
    induction p with
    | nil => intro; rfl
    | cons e p ih => intro sub; cases e; simpa [cost,dist] using ih sub
  | cons R l ih =>
    intro sub
    have b := h.flow va vb R
    rw [cost_cut_cons,ih (fun _ hm => sub (.tail _ hm)),
      (dir R (sub (.head _))).exact_cost,List.map_cons,List.sum_cons]
    unfold cutBill net
    omega

#print axioms Delta.residual_cost

