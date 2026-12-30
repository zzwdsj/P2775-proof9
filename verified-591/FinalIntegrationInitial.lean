import FinalIntegrationWalk
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

noncomputable section
def line (I : InputTree) (W : World) := W.robot::I.route W.robot
def search (I : InputTree) (W : World) : Walk :=
  if W.holes W.robot then dfs I.g I.t (I.n+I.n) W.robot I.n [] else []

def firstLog (I : InputTree) (W : World) : Log :=
  [.read "h[s]" W.robot (W.holes W.robot).toNat] ++
    (ops (search I W) ++ (if W.holes W.robot then
      .calc "D" [(line I W).length-1]::(allFree W.holes (line I W)).1 else []))

def initialCharge (I : InputTree) (W : World) :=
  let l := ticks (search I W)
  let v := lineVec l
  3*inputSlots I.adjacency + 6*I.n + 8 + l.length + 2*v.moved + v.size +
    if W.holes W.robot then
      (allReads W.holes (line I W)).length + ((line I W).all W.holes).toNat else 0

theorem line_order (b : Board I W) :
    (List.range (I.tree.dep W.robot+1)).map (ascent I.tree W.robot)=line I W := by
  apply List.ext_getElem
  · simp [line,InputTree.tree]
  intro i h k
  rw [List.getElem_map,List.getElem_range]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem k]
  simp only [List.length_map,List.length_range] at h
  exact (I.line_at b.start (Nat.le_of_lt_succ h)).symm
#print axioms line_order

theorem search_ticks (I : InputTree) (W : World) :
    ticks (search I W)=initialTicks I.adjacency W.holes W.robot I.n := by
  unfold search initialTicks
  rw [show I.tree.vertices.length=I.n from List.length_range]
  split
  · exact (dfs_eq ..).2
  · rfl
#print axioms search_ticks

theorem initial_projection (b : Board I W) :
    initialCharge I W=initialFee I.adjacency W.holes W.robot I.n ∧
    initialCharge I W≤40*(I.n*I.n) ∧
    ∀ x y z : Walk, search I W=x++y++z →
      inputSlots I.adjacency+2*I.n+(lineVec (ticks x)).cap+(lineVec (ticks (x++y))).cap+
        10*(active (ticks (x++y))+1)+64≤peakCells I.n := by
  have n : I.tree.vertices.length=I.n := List.length_range
  have fee : initialCharge I W=initialFee I.adjacency W.holes W.robot I.n := by
    unfold initialCharge initialFee
    rw [search_ticks,n,line_order b,(all_eq W.holes (line I W)).2.1]
  have h := initial_bounds I.adjacency W.holes W.robot I.n (I.valid_iff.mpr b.start)
  dsimp only at h
  rw [n,← fee] at h
  refine ⟨fee,h.1,fun x y z e => ?_⟩
  rw [show ticks (x++y)=ticks x++ticks y from List.filterMap_append]
  apply h.2 _ _ (ticks z)
  rw [← search_ticks,e]
  simp only [ticks,List.filterMap_append]
#print axioms initial_projection

theorem read_bound (b : Board I W) (u : Nat) (h : u∈allReads W.holes (line I W)) :
    Index u I.n ∧ ∀ width : Nat, 32≤width → u%2^width=u := by
  have m := (all_eq W.holes (line I W)).2.2.subset h
  have ix := (safety b).2.2.2.2.2.1 u m
  exact ⟨ix,fun w hw => by simpa using (unsigned_index ix hw).2.2.2.1⟩
#print axioms read_bound

theorem enter_job (b : Board I W) (init : Option Label) (f : W.holes W.robot=true)
    (bad : (line I W).all W.holes=false) :
    ∃ ne : W.robot≠I.t,
      solve b init=pre (firstLog I W ++ setup I (line I W) W.holes)
        ((driver (b.job f ne) (I.tables (line I W) W.holes) init).1,
        (driver (b.job f ne) (I.tables (line I W) W.holes) init).2.map fun r => returnCode r.2) ∧
      ticks (search I W)=searchLog (b.job f ne) I.n := by
  have ne : W.robot≠I.t := by
    intro e
    simp only [line,e,I.at_target,List.all_cons,List.all_nil,Bool.and_true] at bad
    rw [e,bad] at f
    contradiction
  refine ⟨ne,?_,?_⟩
  · have h := I.path_spec b.start
    unfold pathFrom at h
    unfold line at *
    simp only [solve,pre,firstLog,search,f,dif_pos,if_true,(dfs_eq ..).1,
      path_val,h,all_val,bad,Bool.false_eq_true,if_false,dif_pos ne,line,List.append_assoc,List.cons_append]
  · rw [search_ticks,initialTicks,if_pos f]
    rfl
#print axioms enter_job
end
end P2775Temporal.Scan.FinalIntegration
