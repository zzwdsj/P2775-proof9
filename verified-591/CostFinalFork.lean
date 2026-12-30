import CostFinalPayment
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

theorem sort_mono {a b : Nat} (h : a≤b) : sortCharge a≤sortCharge b :=
  Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h)
#print axioms sort_mono

-- The two colours are sorted separately. The group header is not a push.
def colourFee (l : List Nat) := life 0 l.length+sortCharge l.length

def groupFee (j : Job T W) (u : Nat) (allow : Nat → Bool) :=
  let log := groupTicks j.adj u allow
  let a := (starts log).tail
  log.length+colourFee (a.filter W.holes)+colourFee (a.filter fun z => !W.holes z)

theorem group_fee (j : Job T W) (u : Nat) (vu : T.valid u) (allow : Nat → Bool) :
    let n := T.vertices.length
    groupFee j u allow≤16*n+3*sortCharge n+4 := by
  intro n
  let log := groupTicks j.adj u allow
  have h := fork_collect j u vu allow log [] (List.append_nil _).symm
  have bound (A : Holes) :
      colourFee ((starts log).tail.filter A)≤6*n+2+sortCharge n := by
    have q : ((starts log).tail.filter A).length≤n :=
      Nat.le_trans List.filter_sublist.length_le (by rw [List.length_tail]; exact Nat.le_trans (Nat.sub_le _ _) h.2.2.1)
    exact Nat.add_le_add (Nat.le_trans (vector_life _ _).1 (by omega)) (sort_mono q)
  have a := bound W.holes
  have b := bound fun z => !W.holes z
  have e : log.length≤n*(n+3) := Nat.le_trans h.1 (forest_bound j).1
  have d : n*n≤sortCharge n := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  rw [Nat.mul_add] at e
  dsimp only [groupFee]
  unfold log at a b e
  omega
#print axioms group_fee

def followTests (G : Adj T) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,u => match G.kids u with
    | [v] => 1+followTests G k v
    | _ => 1

theorem follow_tests (G : Adj T) (k u : Nat) : followTests G k u≤k := by
  induction k generalizing u with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [followTests]
    split
    · rename_i v _
      have := ih v
      omega
    omega
#print axioms follow_tests

-- A leaf can stop before the fork. Prepay the other scan and y-loop
-- there too. The two shallow invocations only need the y-loop and exits.
def deepFee (j : Job T W) (v : Nat) :=
  followTests j.adj (T.vertices.length+1-T.dep v) v +
    groupFee j W.robot (fun a => a != T.par W.robot && a != v) +
    (j.adj.g (j.adj.rearScan v).1).length+6

def innerFee (j : Job T W) (z : Seed) :=
  groupFee j (tip z) (· != (invocation z).center W.robot)+8

def peerFee (j : Job T W) (z : Seed) :=
  let u := (invocation z).center W.robot
  groupFee j u (fun v => v != T.par u && v != tip z)+1

theorem degree_cap (j : Job T W) (u : Nat) (vu : T.valid u) :
    (j.adj.g u).length≤T.vertices.length :=
  distinct_length (j.adj.nd u vu) fun v h => ((j.adj.edges u vu v).mp h).2.1
#print axioms degree_cap

theorem fork_fees (j : Job T W) :
    let n := T.vertices.length
    let roots := j.adj.kids W.robot
    let raw := j.adj.seeds W.robot
    let kept := j.adj.kept W.holes W.robot
    (roots.map (deepFee j)).sum≤roots.length*(18*n+3*sortCharge n+11) ∧
    (raw.map (innerFee j)).sum≤raw.length*(16*n+3*sortCharge n+12) ∧
    (kept.map (peerFee j)).sum≤kept.length*(16*n+3*sortCharge n+5) := by
  intro n roots raw kept
  refine ⟨map_cap _ _ _ ?_,map_cap _ _ _ ?_,map_cap _ _ _ ?_⟩
  · intro v m
    have a := follow_tests j.adj (T.vertices.length+1-T.dep v) v
    have b := group_fee j W.robot j.vs (fun a => a != T.par W.robot && a != v)
    have c := degree_cap j _ (j.adj.scanned j.vs j.ns v m).1.valid
    unfold deepFee n
    omega
  · intro z m
    obtain ⟨vu,nu,h⟩ := seed_site j.adj j.vs j.ns m
    have a := group_fee j _ ((j.adj.kid vu nu).mp h).1 (· != (invocation z).center W.robot)
    unfold innerFee n
    omega
  intro z m
  have h := (List.mem_filter.mp ((first_only (j.adj.seenKey W.holes) []
    ((j.adj.seeds W.robot).filter (probeGuard T W.robot W.holes))).1 m)).1
  have a := group_fee j _ (seed_site j.adj j.vs j.ns h).1
    (fun v => v != T.par ((invocation z).center W.robot) && v != tip z)
  dsimp only [peerFee,n]
  omega
#print axioms fork_fees

theorem m_exact (j : Job T W) :
    ((j.adj.kept W.holes W.robot).map fun z => (seedVectors j z).sizeY).sum=mTests j := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro z m
  have h := (List.mem_filter.mp ((first_only (j.adj.seenKey W.holes) []
    ((j.adj.seeds W.robot).filter (probeGuard T W.robot W.holes))).1 m)).1
  obtain ⟨vu,nu,my⟩ := seed_site j.adj j.vs j.ns h
  have e := (j.adj.vector_counts W.holes vu nu my).2.2.1
  cases z <;> exact e
#print axioms m_exact
end P2775Temporal.Scan.Phys
