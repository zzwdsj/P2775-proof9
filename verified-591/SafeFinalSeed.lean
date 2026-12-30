import SafeFinalMove
import FinalBillSignature
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

variable {T : RootedTree} {W : World}

theorem depth_vec {l xs : List Nat} {u : Nat} (hi : T.vertices.length < 1000)
    (p : l.Perm (xs.map (T.cutTree.distance u))) (len : l.length ≤ 999) :
    DepthVec l 999 := by
  refine ⟨len,?_⟩
  intro x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp (p.mem_iff.mp hx)
  have := dist_size T u z
  omega
#print axioms depth_vec

def ForkSafe (b : Vectors) (blocked : Nat) :=
  b.sizeY ≤ 999 ∧ b.sizeG ≤ 999 ∧ b.y0 ≤ 999 ∧
  ∀ m ∈ List.range' 1 b.sizeY,
    let g := (b.y0:Int)+b.gf.length-blocked-m
    Machine g ∧ Machine ((m:Int)-b.y0) ∧ Machine (((m:Int)-b.y0).natAbs:Int) ∧
    (0 ≤ g → g ≤ b.sizeG → ∀ cost ≤ 1001002,
      MoveOK b.yf b.yo (m-1) cost ∧
      MoveOK b.gf b.go g.toNat (cost+(cppAdjust b.yf b.yo (m-1)).1) ∧
      cost+(b.adjust m g.toNat).1 ≤ 2997004 ∧
      (b.adjust m g.toNat).2.2.length=m ∧ (b.adjust m g.toNat).2.1.length=g.toNat)

theorem seed_safe (j : Job T W) {z : Seed} (mem : z ∈ j.adj.seeds W.robot) (R : Region) :
    ForkSafe (seedVectors j z) (blockedCount T W.holes R) := by
  let b := seedVectors j z
  obtain ⟨vu,nu,my⟩ := seed_site j.adj j.vs j.ns mem
  obtain ⟨vy,cy⟩ := (j.adj.kid vu nu).mp my
  obtain ⟨a,g,_⟩ := vector_cap j mem
  change b.sizeY ≤ _ at a
  change b.sizeG ≤ _ at g
  have hi := j.hi
  have bit : b.bit.toNat ≤ 1 := by cases b.bit <;> decide
  unfold Vectors.sizeY at a
  unfold Vectors.sizeG at g
  have yf : DepthVec b.yf 999 := depth_vec hi ((nearest_perm id _).trans
    (j.adj.inner_perm W.holes vy cy)) (show b.yf.length ≤ 999 by omega)
  have yo : DepthVec b.yo 999 := depth_vec hi ((nearest_perm id _).trans
    (j.adj.inner_perm (fun x => !W.holes x) vy cy)) (show b.yo.length ≤ 999 by omega)
  have gf : DepthVec b.gf 999 := depth_vec hi ((nearest_perm id _).trans
    (j.adj.peer_perm W.holes vu nu my)) (show b.gf.length ≤ 999 by omega)
  have go : DepthVec b.go 999 := depth_vec hi ((nearest_perm id _).trans
    (j.adj.peer_perm (fun x => !W.holes x) vu nu my)) (show b.go.length ≤ 999 by omega)
  change ForkSafe b _
  refine ⟨by unfold Vectors.sizeY; omega,by unfold Vectors.sizeG; omega,
    by unfold Vectors.y0; omega,?_⟩
  intro m hm
  obtain ⟨_,_,_,rem,diff,_,ab,_⟩ := (before_m j mem R).2 m hm
  refine ⟨rem,diff,ab,?_⟩
  intro lo up cost hc
  have mm := List.mem_range'_1.mp hm
  unfold Vectors.sizeY at mm
  unfold Vectors.sizeG at up
  have y := move_ok yf yo (m:=m-1) (by omega) (by omega) (cost:=cost) (by omega)
  have yl := y.2.2.2.2.1
  have ye := y.2.2.2.2.2.1
  let k := ((b.y0:Int)+b.gf.length-blockedCount T W.holes R-m).toNat
  have t := move_ok gf go (m:=k) (by unfold k; omega) (by omega)
    (cost:=cost+(cppAdjust b.yf b.yo (m-1)).1) (by omega)
  have gl := t.2.2.2.2.1
  have ge := t.2.2.2.2.2.1
  unfold k at gl ge
  refine ⟨y,t,?_⟩
  simp only [Vectors.adjust,List.length_cons,List.length_map]
  omega
#print axioms seed_safe
end P2775Temporal.Scan.Phys

