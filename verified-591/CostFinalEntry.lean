import CostFinalAdjust
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

-- Two shallow y scans plus the deep-root scan, including the parent edge.
-- Each m range pays for the failed remain/fixed tests even with no ticket.
def rearFee (j : Job T W) (B : Nat) :=
  let b := baseSize j
  let kept := j.adj.kept W.holes W.robot
  life (b-1) 1+prefixFee b+(b+2)+3*((j.adj.g W.robot).length+1)+12+
    ((j.adj.kids W.robot).map (deepFee j)).sum+
    ((j.adj.seeds W.robot).map (innerFee j)).sum+
    (kept.map (peerFee j)).sum+
    (kept.map fun z => (seedVectors j z).sizeY).sum+
    ((tickets j).map (ticketFee j B)).sum

theorem rear_fee (j : Job T W) (B : Nat) : rearFee j B≤8*rearEvents j := by
  let n := T.vertices.length
  let r := (j.adj.kids W.robot).length
  let a := (j.adj.seeds W.robot).length
  let k := (j.adj.kept W.holes W.robot).length
  let t := (tickets j).length
  have pos : 0<n := List.length_pos_of_mem T.root_mem
  have hr := Nat.mul_le_mul_left r (show 18*n+3*sortCharge n+11≤8*(12*n+2*sortCharge n) by omega)
  have ha := Nat.mul_le_mul_left a (show 16*n+3*sortCharge n+12≤8*(8*n+2*sortCharge n+signature n) by omega)
  have hk := Nat.mul_le_mul_left k (show 16*n+3*sortCharge n+5≤8*(8*n+2*sortCharge n+1) by omega)
  have ht := Nat.mul_le_mul_left t (show 16*n+28+2*sortCharge n≤
    8*(14*(n+1)+2*sortCharge n+36*gridWork n) by omega)
  rw [Nat.mul_left_comm r 8] at hr
  rw [Nat.mul_left_comm a 8] at ha
  rw [Nat.mul_left_comm k 8] at hk
  rw [Nat.mul_left_comm t 8] at ht
  obtain ⟨d,i,p⟩ := fork_fees j
  have := tickets_fee j B
  have := (vector_life (baseSize j-1) 1).1
  have := (prefix_life (baseSize j)).1
  have := base_size j
  have := sort_mono (base_size j)
  have := degree_cap j W.robot j.vs
  dsimp only [rearFee,rearEvents]
  rw [m_exact,Nat.add_mul 2 (j.adj.kids W.robot).length]
  unfold n r a k t at *
  omega
#print axioms rear_fee

abbrev ProbePath := Seed → List Vectors
abbrev PassData := Nat × ProbePath

def extraEntry (j : Job T W) (p : PassData) :=
  let M := initWidth T W.robot W.holes
  3*(6*(M*M))+keyTotal j p.2+paymentsCost j p.1

def entryFee (j : Job T W) (p : PassData) :=
  let M := initWidth T W.robot W.holes
  -- six-tag initialization/read/teardown, readback loop exits
  3*(6*(M*M))+6*(M+1)+7+keyTotal j p.2+rearFee j p.1+
    ((tickets j).map (allPairsFee j p.1)).sum

theorem entry_fee (j : Job T W) (p : PassData) :
    entryFee j p≤16*(extraEntry j p+rearEvents j) := by
  have a := rear_fee j p.1
  have b := pairs_fee j p.1
  have pos : 0<initWidth T W.robot W.holes := Nat.succ_pos _
  have sq := Nat.mul_le_mul_left (initWidth T W.robot W.holes) pos
  rw [Nat.mul_one] at sq
  dsimp only [entryFee,extraEntry]
  omega
#print axioms entry_fee

theorem entry_passes (j : Job T W) (ps : List PassData) :
    (ps.map (entryFee j)).sum≤16*((ps.map (extraEntry j)).sum+ps.length*rearEvents j) := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    have := entry_fee j x
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length]
    omega
#print axioms entry_passes
end P2775Temporal.Scan.Phys
