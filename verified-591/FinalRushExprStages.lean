import FinalRushExprScan
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

def probeStart (T : RootedTree) (W : World) (a : ForwardTables) : Log :=
  let w := T.par W.robot
  ([.test "w!=t" (decide (w≠T.root))] ++
    if w=T.root then [] else [.read "h" w (W.holes w).toNat] ++
      if W.holes w then [] else [.read "holes" 1 (a.count holes 1)]) ++
  if w≠T.root ∧ (W.holes w || decide (0<a.count holes 1))=true then
    [.vector "seen" (.make 0)] else []

def chainNote (j : Job T W) (v : Nat) : Log :=
  let z := endpoint j.adj W.robot v
  let fork := decide (3≤(j.adj.g z.node).length)
  chainOps j.adj.g W.holes fork W.robot ⟨0,0,0⟩ (z.path++[z.node]) ++
    if fork then collectRoots j.adj W.holes "other" W.robot (some v) ++
      [.vector "seen" (.make 0)] else []

def ChainFacts (I : InputTree) (W : World) (v : Nat) :=
  let z := endpoint I.adjacency W.robot v
  let xs := z.path++[z.node]
  Follow I.adjacency W.robot v z.path z.node z.ys ∧
  XorSafe I z.node W.robot z.path ∧ Index z.node I.n ∧
  (I.g z.node).length≠2 ∧ (I.g z.node).length≤I.n ∧
  (chainOps I.g W.holes (decide (3≤(I.g z.node).length)) W.robot ⟨0,0,0⟩ xs).filterMap hAccess=
    z.path++(if 3≤(I.g z.node).length then [z.node] else []) ∧
  (∀ k, let q := countChain W.holes (xs.take k)
        q.d≤999 ∧ q.blocked≤q.d ∧ q.total≤q.blocked*q.d ∧ q.blocked*q.d≤998001 ∧
        Machine ((q.blocked:Int)*q.d-q.total) ∧ (q.blocked:Int)*q.d-q.total=q.cost ∧
        q.d+1≤1000 ∧ q.blocked+1≤1000 ∧ q.total+(q.d+1)≤999001) ∧
  (3≤(I.g z.node).length → AllIn (RootOp I W.holes)
    (collectRoots I.adjacency W.holes "other" W.robot (some v)))

inductive StageLog (I : InputTree) (W : World) (a : ForwardTables) : Log → Prop where
  | large : Vertex I W.robot (I.parent W.robot) → 3≤(I.g W.robot).length →
      StageLog I W a [.test "deg>=3" true,.vector "seen" (.make 0)]
  | small : Vertex I W.robot (I.parent W.robot) → ¬3≤(I.g W.robot).length →
      StageLog I W a [.test "deg>=3" false]
  | probe : 3≤(I.g W.robot).length → Index (I.parent W.robot) I.n →
      Index 1 (a.D+2) → Machine (a.count holes 1) → StageLog I W a (probeStart I.tree W a)
  | deep {v} (j : Job I.tree W) : j.adj=I.adjacency → v∈j.adj.kids W.robot →
      ChainFacts I W v → StageLog I W a (chainNote j v)

theorem deep_facts (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t)
    {v} (m : v∈I.adjacency.kids W.robot) : ChainFacts I W v := by
  have h := deep_order (b.job f ne) m
  have obs := h.1.observed W.holes ⟨0,0,0⟩
  have hv := I.valid_iff.mp obs.2.1
  have g := graph_access I b.small _ hv false
  exact ⟨h.1,follow_xor b h.1 b.start,g.1,obs.2.2.2.1,g.2.2.1,h.2.2.2.2,
    chain_prefix W.holes _ h.2.1,fun _ => roots b f ne _ _ _ b.start ne⟩

theorem note_origin (key : Seed → TraceFinal.Key) (ks : List TraceFinal.Key) (xs : List Action)
    (l : Log) (m : Event.note l∈events key ks xs) : Sum.inl l∈xs := by
  induction xs generalizing ks with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | inl es =>
      rcases List.mem_cons.mp m with eq|t
      · cases eq; exact .head _
      · exact .tail _ (ih ks t)
    | inr z =>
      rw [events] at m
      rcases List.mem_cons.mp m with eq|t
      · contradiction
      · exact .tail _ (ih _ t)

theorem stage_origin (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t)
    {l : Log} (m : Event.note l∈traceKeys (b.job f ne) (tab I W)) :
    StageLog I W (tab I W) l := by
  have mem := note_origin _ _ _ _ m
  have eq (es : Log) (zs : List Seed) : Sum.inl l∈stage es zs → l=es := by
    simp [stage]
  have par := (I.step b.start ne).2.1
  have s := vertex b b.start (Nat.le_of_lt par)
  have sm := b.small
  have wd : (tab I W).D<I.n := I.route_size b.start
  have one : 1≤(tab I W).D := by
    change 1≤(I.route W.robot).length
    rw [(I.step b.start ne).2.2,List.length_cons]; omega
  have cap := (tables_safe b).1 1 one
  unfold TraceFinal.stages at mem
  dsimp only at mem
  rcases List.mem_append.mp mem with sh|deep
  · split at sh
    · rename_i large
      rcases List.mem_append.mp sh with x|y
      · rw [eq _ _ x]; exact .large s large
      · rw [eq _ _ y]
        refine .probe large (by unfold Index; omega) (by unfold Index; omega) ?_
        have h : (tab I W).count holes 1≤999000 := cap.2.1
        unfold Machine; omega
    · rename_i small
      rw [eq _ _ sh]; exact .small s small
  · obtain ⟨v,mv,h⟩ := List.mem_flatMap.mp deep
    unfold deepStage at h
    rw [eq _ _ h]
    exact .deep (b.job f ne) rfl mv (deep_facts b f ne mv)
#print axioms deep_facts
#print axioms note_origin
#print axioms stage_origin
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
