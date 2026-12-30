import RushRearSafeGraph
namespace P2775Temporal.Scan.FinalIntegration.RushRearSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def Diff (a : ForwardTables) (i : Nat) (v : Layer → Nat) (extra : Bool) :=
  let x := a.count v (i+1)
  let y := a.count v (i+2)
  let d := roomAt a.D a.layer v extra i
  y≤x ∧ Machine ((x:Int)-y) ∧ Machine d ∧
    (x:Int)-y+(if extra ∧ i=0 then 1 else 0)=(d:Int)

theorem suffix_bounds (h : TableSafe a) {i : Nat} (hi : i≤a.D) :
    a.count targets (i+1)≤1998 ∧ a.count holes (i+1)≤999000 ∧
    Machine ((a.count targets (i+1):Int)+1) ∧
    Machine ((a.count holes (i+1):Int)+(a.layer i).realHole.toNat) := by
  obtain ⟨t,g,_⟩ := h.1 i hi
  rw [suffix_write a targets hi] at t
  rw [suffix_write a holes hi] at g
  unfold Machine
  have bit : (a.layer i).realHole.toNat ≤ 1 := by cases (a.layer i).realHole <;> decide
  omega

theorem diff (h : TableSafe a) {i : Nat} (hi : i<a.D) (e : Bool) :
    Diff a i (if e then holes else targets) e := by
  let v := if e then holes else targets
  have x : a.count v (i+1)≤999000 := by
    have c := h.1 (i+1) hi
    unfold v; split <;> omega
  have y := suffix_write a v (i:=i+1) hi
  change a.count v (i+1)=a.count v (i+2)+v (a.layer (i+1)) at y
  change Diff a i v e
  unfold Diff roomAt
  change a.count v (i+2)≤a.count v (i+1) ∧ Machine ((a.count v (i+1):Int)-a.count v (i+2)) ∧
    Machine ((a.count v (i+1)-a.count v (i+2)+(if e ∧ i=0 then 1 else 0)):Nat) ∧
    _ = ((a.count v (i+1)-a.count v (i+2)+(if e ∧ i=0 then 1 else 0) : Nat):Int)
  unfold Machine
  split <;> omega

inductive SetupOp (I : InputTree) (A : Holes) (l : List Nat) (a : ForwardTables) : Op → Prop where
  | tree {e} : TreeOp I A e → SetupOp I A l a e
  | line {i : Nat} : Index i l.length → Index (listLine l i) I.n →
      SetupOp I A l a (.read "line" i (listLine l i))
  | rd {i v : Nat} (s) : Index i (a.D+2) → Machine v → SetupOp I A l a (.read s i v)
  | wr {i v : Nat} (s) : Index i (a.D+2) → Machine v → SetupOp I A l a (.write s i v)
  | caps {i} : Diff a i targets false → Diff a i holes true →
      SetupOp I A l a (.calc "T H" [roomAt a.D a.layer targets false i,roomAt a.D a.layer holes true i])
  | lower {c : LBCell} : 80≤a.n → c.valid a → c.get a≤998001 →
      SetupOp I A l a (.lower [(c,c.get a)])
  | cell {i q val : Nat} (s) : 80≤a.n → Index i (a.D+1) → Index q (a.n+1) →
      Machine ((q:Int)+1) → val≤998001 → SetupOp I A l a (.calc s [i,q,val])
  | make {n : Nat} (s) : Machine n → SetupOp I A l a (.vector s (.make n))
  | scalar {v : Int} (s) : Machine v → SetupOp I A l a (.calc s [v])
  | assign (s) : 80≤a.n → Machine ((a.D:Int)+1) → Machine ((a.n:Int)+1) →
      SetupOp I A l a (.calc s [a.D+1,a.n+1])

theorem table_ops (h : TableSafe a) (hi : a.n<1000) (path : a.D<a.n)
    (big : 80≤a.n) {i : Nat} (r : i<a.D) (l : List Nat) :
    Covers (SetupOp I W.holes l a) (tableOps a i) := by
  obtain ⟨t,g,_⟩ := h.1 (i+1) r
  obtain ⟨t',g',_⟩ := suffix_bounds h (i:=i+1) r
  change a.count targets (i+2)≤1998 at t'
  change a.count holes (i+2)≤999000 at g'
  have ix : Index (i+1) (a.D+2) := by unfold Index; omega
  have iy : Index (i+2) (a.D+2) := by unfold Index; omega
  unfold tableOps
  refine cat.mpr ⟨cat.mpr ⟨?_,many ?_⟩,cons.mpr ⟨.tree (.test ..),nil⟩⟩
  · simp only [cons,nil,and_true]
    exact ⟨.rd _ ix (by unfold Machine; omega),.rd _ iy (by unfold Machine; omega),
      .rd _ ix (by unfold Machine; omega),.rd _ iy (by unfold Machine; omega),
      .caps (diff h r false) (diff h r true)⟩
  · intro q mq
    have cq := List.mem_range'_1.mp mq
    have tq := h.2 i r q (by omega) false
    have hq := h.2 i r q (by omega) true
    simp only [Bool.false_eq_true,↓reduceIte] at tq hq
    have row : Index i (a.D+1) := by unfold Index; omega
    have col : Index q (a.n+1) := by unfold Index; omega
    have inc : Machine ((q:Int)+1) := by unfold Machine; omega
    simp only [cons,nil,and_true]
    exact ⟨.lower big (by simp only [LBCell.valid]; omega) (by simp only [LBCell.get]; omega),
      .cell _ big row col inc tq.2.2.2,
      .lower big (by simp only [LBCell.valid]; omega) (by simp only [LBCell.get]; omega),
      .cell _ big row col inc hq.2.2.2⟩

noncomputable def tab (I : InputTree) (W : World) := I.tables (line I W) W.holes

theorem on_line (b : Board I W) {i : Nat} (h : i≤(tab I W).D) :
    Index i (line I W).length ∧ Index (listLine (line I W) i) I.n := by
  have p := I.route_size b.start
  change i≤(I.route W.robot).length at h
  have lt : i<(line I W).length := by simp [line]; omega
  have hi := b.small
  refine ⟨by unfold Index; simp only [line,List.length_cons] at *; omega,?_⟩
  rw [listLine,List.getElem?_eq_getElem lt,Option.getD_some]
  exact (safety b).2.2.2.2.2.1 _ (List.getElem_mem lt)

theorem side_ops (b : Board I W) {i : Nat} (h : i≤(tab I W).D) :
    Covers (SetupOp I W.holes (line I W) (tab I W)) (sideOps I (line I W) W.holes i) := by
  have hi := b.small
  have p : (tab I W).D<I.n := I.route_size b.start
  have u := (on_line b h).2
  have hu : listLine (line I W) i<I.n := by unfold Index at u; omega
  have safe : TableSafe (tab I W) := tables_safe b
  obtain ⟨t,g,_⟩ := safe.1 i h
  obtain ⟨t',g',_⟩ := suffix_bounds safe h
  have ix : Index i ((tab I W).D+2) := by unfold Index; omega
  have iy : Index (i+1) ((tab I W).D+2) := by unfold Index; omega
  unfold sideOps
  refine cat.mpr ⟨many ?_,?_⟩
  · intro v mv
    have hv := (I.edge _ hu v mv).1
    refine cat.mpr ⟨?_,?_⟩
    · split
      · exact nil
      · have a := on_line b (i:=i-1) (by omega)
        exact cons.mpr ⟨.line a.1 a.2,nil⟩
    · split
      · exact nil
      · refine cat.mpr ⟨?_,?_⟩
        · split
          · exact nil
          · rename_i ne
            change i≠(tab I W).D at ne
            have a := on_line b (i:=i+1) (by omega)
            exact cons.mpr ⟨.line a.1 a.2,nil⟩
        · split
          · exact nil
          · exact fun e me => .tree (collect_ops b hv hu (by omega) e me)
  · simp only [cons,nil,and_true]
    unfold tab at *
    exact ⟨.rd _ iy (by unfold Machine; omega),.wr _ ix (by unfold Machine; omega),
      .rd _ iy (by unfold Machine; omega),.tree (.read _ u ((safety b).1 _ hu).2.1),
      .wr _ ix (by unfold Machine; omega)⟩

theorem setup_ops (b : Board I W) (f : W.holes W.robot=true) (ne : W.robot≠I.t) :
    Covers (SetupOp I W.holes (line I W) (tab I W)) (setup I (line I W) W.holes) := by
  have j := job_safe (b.job f ne) (I.located b.start (I.path_spec b.start) W.holes)
  obtain ⟨k,g,w,sz,_⟩ := j
  have p : (tab I W).D<I.n := I.route_size b.start
  have hi := b.small
  have len : I.tree.vertices.length=I.n := List.length_range
  have n : (tab I W).n=I.n := rfl
  unfold setup
  refine cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨?_,many ?_⟩,?_⟩,?_⟩
  · simp only [cons,nil,and_true]
    unfold tab at p
    exact ⟨.make _ (by unfold Machine; omega),.make _ (by unfold Machine; omega),
      .make _ (by unfold Machine; omega)⟩
  · intro i m
    exact side_ops b (Nat.le_of_lt_succ (List.mem_range.mp (List.mem_reverse.mp m)))
  · have ix : Index 1 ((tab I W).D+2) := by unfold Index; omega
    simp only [cons,nil,and_true]
    unfold line
    exact ⟨.rd _ ix (by unfold Machine; omega),.rd _ ix (by unfold Machine; omega),
      .scalar _ (by unfold Machine; omega),.make _ (by unfold Machine; omega),.tree (.test ..)⟩
  · split
    · rename_i big
      refine cat.mpr ⟨?_,many ?_⟩
      · have d : Machine (((tab I W).D:Int)+1) := by unfold Machine; omega
        have m : Machine (((tab I W).n:Int)+1) := by unfold Machine; omega
        exact cons.mpr ⟨.assign _ big d m,cons.mpr ⟨.assign _ big d m,nil⟩⟩
      · intro i mi
        exact table_ops (tables_safe b) hi p big (List.mem_range.mp (List.mem_reverse.mp mi)) _
    · exact nil

#print axioms suffix_bounds
#print axioms diff
#print axioms table_ops
#print axioms on_line
#print axioms side_ops
#print axioms setup_ops
end P2775Temporal.Scan.FinalIntegration.RushRearSafe
