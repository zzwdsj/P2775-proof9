import FinalIntCapacity
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World} {z : Seed}

def seedVectors (j : Job T W) (z : Seed) :=
  j.adj.vectors W.holes ((invocation z).center W.robot) (tip z)

theorem vector_cap (j : Job T W) (h : z∈j.adj.seeds W.robot) :
    let b := seedVectors j z
    b.sizeY≤T.vertices.length ∧ b.sizeG≤T.vertices.length ∧
    (j.adj.kids ((invocation z).center W.robot)).length≤T.vertices.length := by
  obtain ⟨vu,nu,my⟩ := seed_site j.adj j.vs j.ns h
  obtain ⟨_,_,a,b⟩ := j.adj.vector_counts W.holes vu nu my
  unfold seedVectors
  dsimp only
  rw [a,b]
  exact ⟨List.countP_le_length,List.countP_le_length,
    distinct_length (j.adj.child_list vu).nd (fun _ m => ((j.adj.kid vu nu).mp m).1)⟩
#print axioms vector_cap

-- Number of inspected positions, including the length test.
def inspected : List Nat → List Nat → Nat
  | x::xs,y::ys => if x=y then 1+inspected xs ys else 1
  | _,_ => 1

theorem inspected_cap (xs ys : List Nat) : inspected xs ys≤xs.length+1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [inspected]
  | cons x xs ih =>
    cases ys with
    | nil => simp [inspected]
    | cons y ys =>
      have := ih ys
      rw [inspected,List.length_cons]
      split <;> omega
#print axioms inspected_cap

def keyEvents (b : Vectors) (path : List Vectors) :=
  2*(b.yo.length+b.yf.length)+
    (path.map fun v => 1+inspected b.yo v.yo+inspected b.yf v.yf).sum

theorem key_bound (j : Job T W) (h : z∈j.adj.seeds W.robot) (path : List Vectors)
    (contract : path.length≤2*((j.adj.kids ((invocation z).center W.robot)).length+1)) :
    keyEvents (seedVectors j z) path≤signature T.vertices.length := by
  let b := seedVectors j z
  obtain ⟨a,_,k⟩ := vector_cap j h
  change b.sizeY≤_ at a
  unfold Vectors.sizeY at a
  have q := map_cap path (fun v => 1+inspected b.yo v.yo+inspected b.yf v.yf)
    (2*T.vertices.length+3) (by
      intro v _
      have := inspected_cap b.yo v.yo
      have := inspected_cap b.yf v.yf
      dsimp only
      omega)
  have p := Nat.le_trans q (Nat.mul_le_mul_right _ (show path.length≤2*(T.vertices.length+1) by omega))
  exact Nat.add_le_add (show 2*(b.yo.length+b.yf.length)≤4*T.vertices.length by omega) p
#print axioms key_bound

theorem before_m (j : Job T W) (h : z∈j.adj.seeds W.robot) (R : Region) :
    let b := seedVectors j z
    let blocked := blockedCount T W.holes R
    fits32 ((b.sizeY:Int)+1) ∧
    ∀ m∈List.range' 1 b.sizeY,
      let y := (b.y0:Int)
      let v := y+b.gf.length
      fits32 y ∧ fits32 v ∧ fits32 (v-blocked) ∧ fits32 (v-blocked-m) ∧
      fits32 ((m:Int)-y) ∧ fits32 (-((m:Int)-y)) ∧ fits32 (((m:Int)-y).natAbs:Int) ∧
      fits32 ((m:Int)+1) := by
  intro b blocked
  obtain ⟨a,g,_⟩ := vector_cap j h
  change b.sizeY≤_ at a
  change b.sizeG≤_ at g
  have bit : b.bit.toNat≤1 := by cases b.bit <;> decide
  have hi := j.hi
  have c : blocked≤T.vertices.length := List.countP_le_length
  unfold Vectors.sizeY at a
  unfold Vectors.sizeG at g
  refine ⟨by unfold fits32 Vectors.sizeY; omega,?_⟩
  intro m hm
  have := List.mem_range'_1.mp hm
  unfold Vectors.sizeY at this
  simp only [fits32,Vectors.y0]
  omega
#print axioms before_m

theorem keys_total (j : Job T W) (path : Seed → List Vectors)
    (contract : ∀ x∈j.adj.seeds W.robot,
      (path x).length≤2*((j.adj.kids ((invocation x).center W.robot)).length+1)) :
    ((j.adj.seeds W.robot).map fun x => keyEvents (seedVectors j x) (path x)).sum≤
      (j.adj.seeds W.robot).length*signature T.vertices.length :=
  map_cap _ _ _ (fun x m => key_bound j m _ (contract x m))
#print axioms keys_total
end P2775Temporal.Scan.Phys
