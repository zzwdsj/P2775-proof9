import FinalRushBillKeys
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem scan_path (p : Nat) (f : Nat → TraceFinal.Run Search) (body : Nat → FinalIntegration.Walk)
    (h : ∀ v, (ops (body v)).length≤3*(ticks (body v)).length) (vs : List Nat) :
    (ops (FinalIntegration.scan p f body vs)).length ≤
      3*(ticks (FinalIntegration.scan p f body vs)).length+1 := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    specialize h v
    unfold ops ticks at *
    rw [FinalIntegration.scan]
    by_cases e : v=p
    · simp only [if_pos e,List.flatMap_cons,List.filterMap_cons,List.length_append,
        List.length_cons,List.length_nil]; omega
    cases he : (f v).2 <;>
      simp only [if_neg e,List.flatMap_cons,List.filterMap_cons,List.flatMap_append,
        List.filterMap_append,List.length_append,List.length_cons,List.length_nil,
        List.flatMap_nil,List.filterMap_nil] <;> omega
#print axioms scan_path

theorem dfs_len (g : Nat → List Nat) (t k u p : Nat) (l : List Nat) :
    (ops (dfs g t k u p l)).length ≤ 3*(ticks (dfs g t k u p l)).length := by
  induction k generalizing u p l with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    let f := fun v => path g t k v u (l++[u])
    have h := scan_path p f (fun v => dfs g t k v u (l++[u])) (fun v => ih v u _) (g u)
    rw [dfs]
    by_cases e : u=t
    · simp [ops,ticks,e]
    unfold ops ticks at *
    unfold f at h
    simp only [if_neg e,List.flatMap_cons,List.filterMap_cons,List.flatMap_append,
      List.filterMap_append,List.length_append,List.length_cons,List.length_nil]
    split <;> simp only [List.flatMap_cons,List.filterMap_cons,List.length_append,List.length_cons,
      List.length_nil,List.flatMap_nil,List.filterMap_nil] <;> omega
#print axioms dfs_len

theorem records_len (I : InputTree) (W : World) :
    (setupCase I W).length=17+5*I.n+2*inputSlots I.adjacency ∧
    destroySolver.length=10 ∧ (destroyInput I).length=I.n+2 := by
  have each (l : List Nat) :
      (l.flatMap fun v => [Record.loopTest 421 true,.input v]).length=2*l.length := by
    induction l <;> simp_all <;> omega
  have rows (l : List Nat) :
      (l.flatMap (inputRow I W)).length=5*l.length+2*(l.map fun i => (I.g i).length).sum := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons,List.length_cons]
      simp only [inputRow,List.length_append,each,List.length_cons,List.length_nil]; omega
  refine ⟨?_,rfl,?_⟩
  · simp only [setupCase,List.length_append,rows,List.length_range,List.length_map,fields,
      List.length_cons,List.length_nil]
    change _=17+5*I.n+2*((List.range I.n).map fun i => (I.g i).length).sum
    omega
  · simp only [destroyInput,List.length_append,List.length_map,List.length_reverse,List.length_range,
      List.length_cons,List.length_nil]; omega
#print axioms records_len

-- Instance records up to i/o, all input elements and row headers, line moves
-- and the destruction of its surviving prefix. EOF belongs only to the file.
noncomputable def shell (I : InputTree) (W : World) (v : Int) :=
  let w := lineVec (ticks (search I W))
  (setupCase I W).length + destroySolver.length + (destroyInput I).length +
    2*(2*I.n+inputSlots I.adjacency)+(firstLog I W).length+2*w.moved+w.size+
    1+(if W.holes W.robot then 1 else 0)+1+(if v<0 then 1 else 2)

theorem shell_le (b : Board I W) (v : Int) : shell I W v ≤ 240*(I.n*I.n) := by
  have p : (ops (search I W)).length≤3*(ticks (search I W)).length := by
    unfold search
    split
    · exact dfs_len .. 
    · exact Nat.le_refl _
  have lim := (initial_projection b).2.1
  obtain ⟨x,y,z⟩ := records_len I W
  simp only [shell,x,y,z,firstLog,List.length_append,List.length_cons,List.length_nil,
    (all_eq ..).1,List.length_map,initialCharge] at lim ⊢
  cases e : W.holes W.robot <;> cases h : (line I W).all W.holes <;>
    simp only [e,h,Bool.false_eq_true,if_false,if_true,List.length_append,List.length_map,
      List.length_cons,List.length_nil,Bool.toNat] at lim ⊢ <;> split <;> omega
#print axioms shell_le

-- side headers, two suffix arrays, their installation and end of scope,
-- where, both table argument temporaries, row headers and final loop tests.
def setupExtra (j : Job T W) (a : ForwardTables) :=
  let rs := rows T W.robot W.holes
  let D := rs.length
  let n := T.vertices.length
  (backwards j a).length+
    ((List.range (T.dep W.robot+1)).reverse.map (sideCharge j a)).sum+
    2*(D+1)+4*(D+2)+16+
    tableDebit n D (rs.map targets).sum (rs.map holes).sum (decide (80≤n))+
    if 80≤n then 8+4*(D+1)+2*D+1 else 0

theorem setup_le (j : Job T W) (a : ForwardTables) (p : Nat) :
    setupExtra j a ≤ 4*setupCharge j a p := by
  have h : (rows T W.robot W.holes).length=T.dep W.robot := by simp [rows]
  simp only [setupExtra,setupCharge]
  rw [setup_debit j,h]
  split <;> omega
#print axioms setup_le

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
