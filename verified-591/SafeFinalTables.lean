import SafeFinalGraph
import SafeFinalEntry
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local

theorem suffix_cap {D cap : Nat} {v : Nat → Nat} (h : ∀ i ≤ D, v i ≤ cap) (i : Nat) :
    suffixCells D v i ≤ (D+1-i)*cap := by
  suffices ∀ k i, D+1-i=k → suffixCells D v i ≤ k*cap from this _ _ rfl
  intro k
  induction k with
  | zero =>
    intro j hj
    unfold suffixCells
    rw [back_read _ _ _ _ j (by omega),if_neg (by omega)]
    exact Nat.zero_le _
  | succ k ih =>
    intro j hj
    have b := ih (j+1) (by omega)
    unfold suffixCells at b ⊢
    rw [back_read _ _ _ _ j (by omega),if_pos (by omega),Nat.succ_mul]
    exact Nat.add_le_add b (h j (by omega))
#print axioms suffix_cap

theorem table_cell {n D i q : Nat} (hi : n < 1000) (path : D < n)
    (r : Nat → Layer) (v : Layer → Nat) (cap : Nat → Nat)
    (step : ∀ j, j<D → cap j=v (r (j+1))) (size : ∀ j, j<D → cap j ≤ n+2)
    (row : i<D) (col : q≤n) :
    let below := fillLB n D cap (i+1) (q-cap i)
    Index (i+1) (D+1) ∧ Index q (n+1) ∧ Machine ((q:Int)-cap i) ∧
    Index (max 0 ((q:Int)-cap i)) (n+1) ∧
    max 0 ((q:Int)-cap i)=↑(q-cap i : Nat) ∧
    fillLB n D cap i q=q+below ∧ q+below ≤ 998001 := by
  intro below
  have p := size i row
  have e : fillLB n D cap i q=q+below := by
    unfold below
    rw [fill_read n D _ r v step i q col,fill_read n D _ r v step (i+1) _ (by omega)]
    unfold tailLayers
    rw [show D+1-(i+1)=D+1-(i+1+1)+1 by omega,List.range'_succ,List.map_cons,lb,step i row]
  have b := Nat.le_trans (lb_bound v (tailLayers r D (i+1)) q)
    (Nat.mul_le_mul (show (tailLayers r D (i+1)).length ≤ 999 by simp [tailLayers]; omega)
      (show q ≤ 999 by omega))
  rw [← fill_read n D _ r v step i q col,e] at b
  unfold Index Machine
  omega
#print axioms table_cell

def TableSafe (a : ForwardTables) :=
  (∀ i ≤ a.D, a.count targets i ≤ 1998 ∧ a.count holes i ≤ 999000 ∧
    (a.layer i).side.length ≤ a.n ∧ (a.layer i).canStop ≤ 1) ∧
  ∀ i < a.D, ∀ q ≤ a.n, ∀ extra : Bool,
    let v := if extra then holes else targets
    let cap := roomAt a.D a.layer v extra i
    let tab := fillLB a.n a.D (roomAt a.D a.layer v extra)
    Machine ((q:Int)-cap) ∧ Index (max 0 ((q:Int)-cap)) (a.n+1) ∧
    tab i q=q+tab (i+1) (q-cap) ∧ tab i q ≤ 998001

theorem tables_safe {I : InputTree} {W : World} (b : Board I W) :
    TableSafe (I.tables (W.robot::I.route W.robot) W.holes) := by
  let a := I.tables (W.robot::I.route W.robot) W.holes
  have hi : a.n < 1000 := b.small
  have path : a.D < a.n := I.route_size b.start
  have localSize (i : Nat) (h : i ≤ a.D) :
      (a.layer i).side.length ≤ a.n ∧ (a.layer i).canStop ≤ 1 := by
    change (cppLayer _ _ _ _ _ _).side.length ≤ I.n ∧ (cppLayer _ _ _ _ _ _).canStop ≤ 1
    rw [I.layer_at b.start (I.path_spec b.start) h W.holes]
    have sub := distinct_length (w:=I.tree.vertices) (side_index (A:=W.holes)
      (T:=I.tree) (fun x hx => I.valid_iff.mpr (b.valid x hx)) W.robot i).unique
      (fun x m => I.valid_iff.mpr (b.valid x (((side_index (T:=I.tree)
        (A:=W.holes) (fun x hx => I.valid_iff.mpr (b.valid x hx)) W.robot i).mem x).mp m).1))
    have len : I.tree.vertices.length=I.n := List.length_range
    simp only [row,List.length_map]
    exact ⟨Nat.le_trans sub (Nat.le_of_eq len),by split <;> omega⟩
  have bound (i : Nat) (h : i ≤ a.D) : targets (a.layer i) ≤ 2 ∧ holes (a.layer i) ≤ a.n+1 := by
    have := localSize i h
    have bit : (a.layer i).realHole.toNat ≤ 1 := by cases (a.layer i).realHole <;> decide
    unfold targets holes; omega
  change TableSafe a
  constructor
  · intro i h
    have t := suffix_cap (v:=fun j => targets (a.layer j)) (D:=a.D) (fun j hj => (bound j hj).1) i
    have u := suffix_cap (v:=fun j => holes (a.layer j)) (D:=a.D) (fun j hj => (bound j hj).2) i
    have := Nat.mul_le_mul (show a.D+1-i ≤ 999 by omega) (show a.n+1 ≤ 1000 by omega)
    exact ⟨Nat.le_trans t (by omega),Nat.le_trans u (by omega),localSize i h⟩
  · intro i h q hq extra v cap tab
    let w := fun r : Layer => if extra then holeRoom r else targets r
    have step (j : Nat) (hj : j<a.D) : roomAt a.D a.layer v extra j=w (a.layer (j+1)) := by
      simp only [roomAt,suffix_diff a.D (j+1) _ hj]
      have idx : (a.layer (j+1)).idx=j+1 := rfl
      cases extra <;> simp [w,v,holeRoom,extraHole,idx]
    have size (j : Nat) (hj : j<a.D) : roomAt a.D a.layer v extra j ≤ a.n+2 := by
      rw [step j hj]
      have := bound (j+1) hj
      cases extra <;> simp [w,holeRoom,extraHole] <;> first | omega | (split <;> omega)
    obtain ⟨_,_,m,ix,_,eq,cap'⟩ := table_cell hi path a.layer w _ step size h hq
    exact ⟨m,ix,eq,Nat.le_trans (Nat.le_of_eq eq) cap'⟩
#print axioms tables_safe
end P2775Temporal.Scan.Phys

