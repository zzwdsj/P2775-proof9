import FinalRushExprEntries
namespace P2775Temporal.Scan.FinalIntegration.FinalRushExpr
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {M H D B : Nat}
local notation "AllIn" => RushRearSafe.Covers

variable {n i K : Nat} {rs cs : List Layer} {L : Calls}

def Reads (I : InputTree) (W : World) (r : Layer) :=
  let a := tab I W
  let k := r.idx
  let x := listLine (line I W) k
  let depths := fun A => sideArray I.g (listLine (line I W)) I.n a.D k A
  Index k (line I W).length ∧ Index x I.n ∧ Index k (a.D+1) ∧
  (line I W)[k]?=some x ∧ r.realHole=W.holes x ∧
  r.side=ordered (depths W.holes) ∧ r.terminal=decide (k=a.D) ∧
  r.canStop=(if k<a.D ∧ 0<(depths W.holes).length+(depths (fun u => !W.holes u)).length then 1 else 0) ∧
  Machine ((k:Int)+1)

theorem reads (b : Board I W) (u : Located (tab I W) n i rs) : AllIn (Reads I W) rs := by
  intro r m
  rw [← u.tail,tailLayers] at m
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp m
  have lim := List.mem_range'_1.mp mk
  have hk : k≤(tab I W).D := by omega
  have small : (tab I W).D<I.n := I.route_size b.start
  have hi := b.small
  obtain ⟨ix,xx⟩ := on_line b hk
  have lt : k<(line I W).length := by unfold Index at ix; omega
  refine ⟨ix,xx,?_,?_,rfl,rfl,rfl,rfl,?_⟩
  · change Index k ((tab I W).D+1); unfold Index; omega
  · change (line I W)[k]?=some (listLine (line I W) k)
    rw [listLine,List.getElem?_eq_getElem lt]; rfl
  · change Machine ((k:Int)+1); unfold Machine; omega

def Control (I : InputTree) (W : World) : Part → Prop
  | .stop => True
  | .last r B L => L.isEmpty=false ∧ B≤infCost ∧ r.terminal=true ∧ Reads I W r
  | .st i B r rs L => L.isEmpty=false ∧ B≤infCost ∧ Reads I W r ∧
      Located (tab I W) I.tree.vertices.length i (r::rs) ∧ Station r
  | .co i B p cs rs L => L.isEmpty=false ∧ B≤infCost ∧
      Located (tab I W) I.tree.vertices.length i (cs++rs) ∧
      cs≠[] ∧ (∀ r∈cs, Plain r) ∧ Boundary rs ∧ AllIn (Reads I W) (cs++rs) ∧
      Index (i+cs.length) ((tab I W).D+2) ∧
      Machine ((i:Int)+cs.length-1) ∧ Machine (3*((cs.length:Int)+1)*(2*I.n+1))

theorem controls (b : Board I W) (q : LoopPlan rs)
    (u : Located (tab I W) I.tree.vertices.length i rs) (p : Trials) (bud : B≤infCost) :
    AllIn (Control I W) (pieces (tab I W) I.tree.vertices.length i p q L B) := by
  induction q generalizing i p B L with
  | @last r ht =>
    rw [pieces]
    split
    · exact cons.mpr ⟨trivial,nil⟩
    rename_i ne
    exact cons.mpr ⟨⟨Bool.eq_false_iff.mpr ne,bud,ht,reads b u _ (.head _)⟩,nil⟩
  | @station r rs st bit tail ih =>
    rw [pieces]
    split
    · exact cons.mpr ⟨trivial,nil⟩
    rename_i ne
    exact cons.mpr ⟨⟨Bool.eq_false_iff.mpr ne,bud,reads b u _ (.head _),u,st⟩,
      ih (Located.next (cs:=[r]) (rs:=rs) u) _ bud⟩
  | @chain cs rs hn pl edge t ih =>
    rw [pieces]
    split
    · exact cons.mpr ⟨trivial,nil⟩
    rename_i ne
    have len := u.stop
    rw [List.length_append] at len
    have hi := b.small
    have hd : (tab I W).D<I.n := I.route_size b.start
    have prod := Nat.mul_le_mul (show 3*(cs.length+1)≤3003 by omega)
      (show 2*I.n+1≤1999 by omega)
    refine cons.mpr ⟨⟨Bool.eq_false_iff.mpr ne,bud,u,hn,pl,edge,reads b u,
      by unfold Index; omega,by unfold Machine; omega,?_⟩,?_⟩
    · have eq : 3*((cs.length:Int)+1)*(2*I.n+1)=↑(3*(cs.length+1)*(2*I.n+1):Nat) := by simp
      rw [eq]; unfold Machine; omega
    · split
      · rename_i lt; exact ih u.next _ (Nat.le_trans (Nat.le_of_lt lt) bud)
      · exact ih u.next _ bud

theorem round_controls (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t)
    {d : StageData} (md : d∈roundsUsed (b.job f ne)) :
    AllIn (Control I W) (segments (b.job f ne) (tab I W) d) :=
  controls b _ (I.located b.start (I.path_spec b.start) W.holes) _ (stage_bound _ md)

def EndSafe (j : Job T W) (d : StageData) :=
  let r := j.attempt d.1 d.2
  Machine r.1 ∧ Machine (bestCost r.2) ∧
  (if bestCost r.2<infCost then RushFrontSafe.leave j d=[.test "answer<INF" true]
   else if r.1=infCost then
     RushFrontSafe.leave j d=[.test "answer<INF" false,.test "budget==INF" true]
   else RushFrontSafe.leave j d=[.test "answer<INF" false,.test "budget==INF" false]++
     retryOps T.vertices.length r.1)

theorem end_safe (j : Job T W) {d : StageData} (md : d∈roundsUsed j) : EndSafe j d := by
  let r := j.attempt d.1 d.2
  have lim : r.1=d.2 ∨ Reduced T.vertices.length d.1 d.2 r.1 :=
    policy_end j.hi (treePlan j.va j.vs j.ns) (j.adj.start W.robot W.holes d.2)
  have bud := stage_bound j md
  have hi := j.hi
  have sub (l : List Nat) (v : Nat) : l.foldl min v≤v := by
    induction l generalizing v with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact Nat.le_trans (ih _) (Nat.min_le_left ..)
  have low : bestCost r.2≤infCost := sub _ _
  unfold EndSafe
  refine ⟨?_,?_,?_⟩
  · change Machine r.1
    unfold Reduced infCost at lim
    unfold infCost at bud
    unfold Machine; omega
  · change Machine (bestCost r.2); unfold infCost at low; unfold Machine; omega
  · by_cases h : bestCost r.2<infCost <;> by_cases e : r.1=infCost <;>
      simp [RushFrontSafe.leave,exits,← show r=j.attempt d.1 d.2 from rfl,h,e]
#print axioms reads
#print axioms controls
#print axioms round_controls
#print axioms end_safe
end P2775Temporal.Scan.FinalIntegration.FinalRushExpr
