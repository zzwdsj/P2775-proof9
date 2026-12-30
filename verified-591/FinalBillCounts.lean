import FriendStoreTail
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Global P2775Actual P2775Local
variable {T : RootedTree} {s : Nat} {W : World}


def pairs (j : Job T W) :=
  let G := j.adj
  let xs := G.kids W.robot
  2*visitsAt T W.robot xs + (xs.map fun a => visitsAt T (G.rearScan a).1 (G.rearScan a).2).sum

def mTests (j : Job T W) := ((j.adj.kept W.holes W.robot).map (weight T W.robot)).sum
def tickets (j : Job T W) := (j.adj.kept W.holes W.robot).flatMap (j.adj.countedTickets W.robot W.holes)
theorem raw_pairs (j : Job T W) :
    ((j.adj.seeds W.robot).map (weight T W.robot)).sum ≤ pairs j := by
  unfold pairs
  dsimp only
  let G := j.adj
  let xs := G.kids W.robot
  have h := (all_forks (G.child_list j.vs) (fun a => (G.rearScan a).1)
    (fun a => (G.rearScan a).2) (fun a m => (G.scanned j.vs j.ns a m).1)
    (fun a m => (G.scanned j.vs j.ns a m).2)).2.2
  have ch : ((xs.map Seed.child).map (weight T W.robot)).sum=visitsAt T W.robot xs := by
    rw [List.map_map]; rfl
  have pr : ((xs.map Seed.probe).map (weight T W.robot)).sum=visitsAt T W.robot xs := by
    rw [List.map_map]; rfl
  change ((G.seeds W.robot).map _).sum ≤ _
  rw [Adj.seeds,List.map_append,sum_append,Adj.deepSeeds,deep_weight]
  dsimp only [G,xs] at *
  split
  · rw [List.map_append,sum_append,ch]
    split
    · rw [pr]; omega
    · simp only [List.map_nil,List.sum_nil]; omega
  · simp only [List.map_nil,List.sum_nil]; omega
#print axioms raw_pairs

theorem kept_pairs (j : Job T W) :
    ((j.adj.kept W.holes W.robot).map (weight T W.robot)).sum ≤ pairs j := by
  have mono {l r : List Nat} (h : l.Sublist r) : l.sum≤r.sum := by
    induction h with
    | slnil => exact Nat.le_refl _
    | cons => rw [List.sum_cons]; omega
    | cons₂ => rw [List.sum_cons,List.sum_cons]; omega
  apply Nat.le_trans _ (raw_pairs j)
  exact mono (((first_sub _ _ _).trans List.filter_sublist).map _)
#print axioms kept_pairs

theorem ticket_pairs (j : Job T W) :
    ((j.adj.kept W.holes W.robot).flatMap (j.adj.countedTickets W.robot W.holes)).length ≤
      pairs j := by
  apply Nat.le_trans _ (kept_pairs j)
  generalize e : j.adj.kept W.holes W.robot=l
  have h := ticket_size j
  rw [e] at h
  clear e
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (.head _)) (ih (fun z m => h z (.tail _ m)))
#print axioms ticket_pairs
end P2775Temporal.Scan.Phys
