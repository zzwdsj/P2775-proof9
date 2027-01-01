import FriendCppRetry
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Global P2775Actual P2775Local
variable {T : RootedTree} {s : Nat} {W : World}

def weight (T : RootedTree) (s : Nat) : Seed → Nat
  | .child y | .probe y => T.vertices.countP (limb T s y)
  | .deep _ u y => T.vertices.countP (limb T u y)

theorem sum_append (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x l ih => simp [ih,Nat.add_assoc]
#print axioms sum_append

theorem deep_weight (G : Adj T) (s : Nat) (xs : List Nat) :
    ((xs.flatMap fun a => G.follow (T.vertices.length+1-T.dep a) [] a).map (weight T s)).sum =
    (xs.map fun a => visitsAt T (G.rearScan a).1 (G.rearScan a).2).sum := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨path,e⟩ := G.locate_follow (T.vertices.length+1-T.dep a) a []
    rw [List.flatMap_cons,List.map_append,sum_append,ih,e,List.map_map]
    rfl
#print axioms deep_weight

theorem seed_weight (j : Job T W) :
    ((j.adj.seeds W.robot).map (weight T W.robot)).sum ≤ 3*T.vertices.length := by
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
#print axioms seed_weight

theorem first_sub {α β : Type} [DecidableEq β] (f : α → β) (seen : List β) (l : List α) :
    (firstOnly f seen l).Sublist l := by
  induction l generalizing seen with
  | nil => exact .slnil
  | cons x l ih =>
    rw [firstOnly]
    split
    · exact (ih seen).cons x
    · exact (ih _).cons₂ x
#print axioms first_sub

theorem kept_weight (j : Job T W) :
    ((j.adj.kept W.holes W.robot).map (weight T W.robot)).sum ≤ 3*T.vertices.length := by
  have mono {l r : List Nat} (h : l.Sublist r) : l.sum≤r.sum := by
    induction h with
    | slnil => exact Nat.le_refl _
    | cons => rw [List.sum_cons]; omega
    | cons₂ => rw [List.sum_cons,List.sum_cons]; omega
  apply Nat.le_trans _ (seed_weight j)
  exact mono (((first_sub _ _ _).trans List.filter_sublist).map _)
#print axioms kept_weight

theorem m_count (b : Vectors) (blocked : Nat) (fixed need : Bool) (y h walk : Nat) :
    (b.mScan blocked fixed need y h walk).length≤b.sizeY := by
  unfold Vectors.mScan
  refine Nat.le_trans (friend_flat _ _ 1 ?_) (by simp)
  intro a _
  dsimp only
  split <;> simp
#print axioms m_count

theorem ticket_size (j : Job T W) (z : Seed) (mem : z∈j.adj.kept W.holes W.robot) :
    (j.adj.countedTickets W.robot W.holes z).length≤weight T W.robot z := by
  let G := j.adj
  have h := (first_only (G.seenKey W.holes) [] ((G.seeds W.robot).filter (probeGuard T W.robot W.holes))).1 mem
  rw [G.counted_eq j.vs j.ns W.holes mem]
  cases (G.cover j.vs j.ns z).mp (List.mem_filter.mp h).1 with
  | child vy _ cy | probe vy _ _ cy =>
    exact Nat.le_trans (m_count _ _ _ _ _ _ _) (Nat.le_of_eq
      (G.vector_counts W.holes j.vs j.ns ((G.kid j.vs j.ns).mpr ⟨vy,cy⟩)).2.2.1)
  | @deep l u y a r d _ cy w _ =>
    have vv := P2775Tree.Walk.valid_vertices w j.vs
    have vu := vv u (by simp)
    have vy := vv y (by simp)
    exact Nat.le_trans (m_count _ _ _ _ _ _ _) (Nat.le_of_eq
      (G.vector_counts W.holes vu (deep_nonroot d) ((G.kid vu (deep_nonroot d)).mpr ⟨vy,cy⟩)).2.2.1)
#print axioms ticket_size

theorem ticket_total (j : Job T W) :
    ((j.adj.kept W.holes W.robot).flatMap (j.adj.countedTickets W.robot W.holes)).length ≤
      3*T.vertices.length := by
  apply Nat.le_trans _ (kept_weight j)
  generalize e : j.adj.kept W.holes W.robot=l
  have h := ticket_size j
  rw [e] at h
  clear e
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (.head _)) (ih (fun z m => h z (.tail _ m)))
#print axioms ticket_total
end P2775Temporal.Scan.Phys
