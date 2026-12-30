import FinalRushBillGrid
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem fork_len (G : Adj T) (k v : Nat) (l : List Nat) :
    (G.firstFork k l v).path.length ≤ l.length+followTests G k v := by
  induction k generalizing v l with
  | zero => simp [Adj.firstFork,followTests]
  | succ k ih =>
    rw [Adj.firstFork,followTests]
    split
    · rename_i y ey
      rw [ey]
      dsimp only
      have h := ih y (l++[v])
      simp only [List.length_append,List.length_cons,List.length_nil] at h
      omega
    · simp
#print axioms fork_len

theorem chain_len (g : Nat → List Nat) (A : Holes) (b : Bool) (p : Nat)
    (q : ChainStats) (xs : List Nat) :
    (chainOps g A b p q xs).length ≤ 6*xs.length := by
  induction xs generalizing p q with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    specialize ih x (q.push A x)
    rw [chainOps]
    cases b <;> cases e : A x <;> cases h : decide ((g x).length=2) <;>
      simp only [Bool.false_eq_true,if_false,if_true,Bool.false_or,Bool.true_or,
        List.length_append,List.length_cons,List.length_nil] <;> omega
#print axioms chain_len

def deepSpend (j : Job T W) (v : Nat) :=
  let G := j.adj
  let t := G.cppLocate (T.vertices.length+1-T.dep v) [] W.robot v
  let d := (G.g t.node).length
  let b := decide (3≤d)
  1+(chainOps G.g W.holes b W.robot ⟨0,0,0⟩ (t.path++[t.node])).length+
    if b then groupCharge W.holes (rootTrace G W.holes "other" W.robot (some v))+d+5 else 0

theorem deep_le (j : Job T W) (v : Nat) (m : v∈j.adj.kids W.robot) :
    deepSpend j v ≤ 6*deepFee j v := by
  obtain ⟨vv,nv,pv⟩ := (j.adj.kid j.vs j.ns).mp m
  let k := T.vertices.length+1-T.dep v
  let t := j.adj.cppLocate k [] W.robot v
  have h := j.adj.cpp_locate (k:=k) vv nv pv (by unfold k; omega) []
  have len : t.path.length ≤ followTests j.adj k v := by
    unfold t; rw [h.1]; simpa using fork_len j.adj k v []
  have node : t.node=(j.adj.rearScan v).1 := congrArg Prod.fst h.2.1
  have maskEq : FinalIntegration.mask T W.robot (some v) =
      (fun w => w != T.par W.robot && w != v) := by
    funext w; apply Bool.eq_iff_iff.mpr; simp [FinalIntegration.mask]
  let b := decide (3≤(j.adj.g t.node).length)
  have c := chain_len j.adj.g W.holes b W.robot ⟨0,0,0⟩ (t.path++[t.node])
  rw [List.length_append] at c
  simp only [deepSpend,deepFee,(root_eq j "other" W.robot (some v) j.vs j.ns).2.2.1,
    maskEq,← node]
  simp only [List.length_cons,List.length_nil] at c
  unfold b t k at *
  split <;> omega
#print axioms deep_le

def shallowSpend (j : Job T W) (a : ForwardTables) :=
  let d := (j.adj.g W.robot).length
  let w := T.par W.robot
  let fork := d+5
  d+2 + if 3≤d then
    fork+1 + if w=T.root then 0 else
      1 + (if W.holes w then 0 else 1) +
        if W.holes w || decide (0<a.count holes 1) then fork else 0
  else 0

def innerSpend (j : Job T W) (a : ForwardTables) (r : SetLog j) (z : Seed) :=
  groupCharge W.holes (rootTrace j.adj W.holes "inner" (tip z) none) + 2 +
    (if inserted j a z || r.eager z then 2 else 0) +
    (if inserted j a z then 1 else 4)

def peerSpend (j : Job T W) (z : Seed) :=
  groupCharge W.holes (rootTrace j.adj W.holes "peer" ((invocation z).center W.robot)
    (some (tip z)))+2

def mSpend (B : Nat) (t : Fork × Nat) :=
  let f := t.1
  let m := t.2
  1+(mTest f m).1.length+
    if (mTest f m).2 then 2+(if (candidate f m).1>B then 0 else 5) else 0

theorem m_le (B : Nat) (ts : List (Fork × Nat)) :
    (ts.map (mSpend B)).sum ≤ 14*ts.length := by
  rw [Nat.mul_comm]
  apply map_cap
  intro t _
  have h : (mTest t.1 t.2).1.length ≤ 6 := by
    simp only [mTest]
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil] <;> decide
  simp only [mSpend]
  repeat' split
  all_goals omega
#print axioms m_le

def directSpend (j : Job T W) (a : ForwardTables) (B : Nat) :=
  let p := cppPrefix (j.adj.sideDepths W.holes W.robot++[0])
  1+((List.range p.length).map fun l =>
    1+weightCode (offer (entryWidth j a) (a.count holes 1) B
      (⟨0,l,0,false⟩,p[l]?.getD 0+l))).sum

theorem direct_le (j : Job T W) (a : ForwardTables) (B : Nat) :
    directSpend j a B≤11*(baseSize j+2) := by
  let b := j.adj.sideDepths W.holes W.robot++[0]
  have e : (cppPrefix b).length=baseSize j+1 := by
    rw [cppPrefix,(running_spec ..).1,ordered,(nearest_perm ..).length_eq]; rfl
  have h := map_cap (List.range (cppPrefix b).length) (fun l =>
    1+weightCode (offer (entryWidth j a) (a.count holes 1) B
      (⟨0,l,0,false⟩,(cppPrefix b)[l]?.getD 0+l))) 11
    (fun l _ => Nat.add_le_add_left (offer_len ..) 1)
  rw [List.length_range,e] at h
  unfold directSpend
  unfold b at h e
  dsimp only
  rw [e]
  omega
#print axioms direct_le

def forksSpend (j : Job T W) (a : ForwardTables) (B : Nat) (r : SetLog j) :=
  shallowSpend j a + ((j.adj.kids W.robot).map (deepSpend j)).sum+
    ((actualSeeds j a).map (innerSpend j a r)).sum+
    (((traceKeys j a).filterMap (selected false)).map (peerSpend j)).sum+
    ((attemptsM j a).map (mSpend B)).sum

theorem rear_le (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) (r : SetLog j) :
    life (baseSize j-1) 1 + prefixCharge (baseSize j)+directSpend j a B+forksSpend j a B r
      ≤ 14*workRear j a B := by
  have sh : shallowSpend j a≤3*((j.adj.g W.robot).length+1)+18 := by
    simp only [shallowSpend]; repeat' split
    all_goals omega
  have deep := sum_le _ _ _ _ (deep_le j)
  have inn : ((actualSeeds j a).map (innerSpend j a r)).sum ≤
      1*((j.adj.seeds W.robot).map (innerFee j)).sum := by
    rw [raw_eq j u]
    apply Nat.le_trans _ (Nat.mul_le_mul_left 1 (sub_sum _ (probeGuard T W.robot W.holes) _))
    apply sum_le
    intro z m
    rw [(fork_charges j z (List.mem_filter.mp m).1 0).1]
    unfold innerSpend
    split <;> split <;> omega
  have peer : (((traceKeys j a).filterMap (selected false)).map (peerSpend j)).sum ≤
      2*(((traceKeys j a).filterMap (selected false)).map (peerFee j)).sum := by
    apply sum_le
    intro z _
    unfold peerSpend peerFee
    have maskEq (v w : Nat) : FinalIntegration.mask T v (some w) =
        (fun x => x != T.par v && x != w) := by
      funext x; apply Bool.eq_iff_iff.mpr; simp [FinalIntegration.mask]
    have gen (v : Nat) (s : Option Nat) :
        groupCharge W.holes (rootTrace j.adj W.holes "peer" v s)=
          groupFee j v (FinalIntegration.mask T v s) := by
      simp only [groupCharge,rootTrace,groupFee,colourFee,colour_count]
      rw [← List.length_map (f:=tick),(group_eq _ W.holes ..).1]
    rw [gen,maskEq]
    dsimp only
    omega
  have m := m_le B (attemptsM j a)
  have d := direct_le j a B
  simp only [workRear,forksSpend,life_eq]
  omega
#print axioms rear_le

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
