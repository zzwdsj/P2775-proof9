import FinalIntScore
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}
theorem map_cap {α : Type} (l : List α) (f : α → Nat) (b : Nat) (ok : ∀ x∈l, f x≤b) :
    (l.map f).sum≤l.length*b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ b]
    exact Nat.add_le_add (ok x (.head _)) (ih fun z m => ok z (.tail _ m))
#print axioms map_cap

def gridVisits (d : Grid) (M B : Nat) (rs : List Layer) :=
  let a := d.as.takeWhile (d.outer M B)
  let c := fun i => (d.ls.takeWhile (d.inner M B rs i)).length+1
  a.length+1+(a.map c).sum

theorem visit_cap (d : Grid) (M B : Nat) (rs : List Layer) :
    gridVisits d M B rs≤(M+1)*(M+2) := by
  obtain ⟨a,b,_⟩ := grid_tests d M B rs
  have h := map_cap (d.as.takeWhile (d.outer M B))
    (fun i => (d.ls.takeWhile (d.inner M B rs i)).length+1) (M+1)
    (fun i _ => Nat.le_trans (b i) (Nat.succ_le_succ (Nat.sub_le _ _)))
  have u := Nat.le_trans h (Nat.mul_le_mul_right _ (show (d.as.takeWhile (d.outer M B)).length≤M+1 by omega))
  unfold gridVisits
  dsimp only
  rw [Nat.mul_succ (M+1) (M+1)]
  omega
#print axioms visit_cap

def gridCharge (d : Grid) (M B : Nat) (rs : List Layer) :=
  let a := d.ready.length
  let b := d.locked.length
  12+2*(a+1)+2*(b+1)+sortCharge a+sortCharge b+gridVisits d M B rs

def actualGrid (_j : Job T W) (B : Nat) (x : Ticket) (r z : Pay) :=
  let t := x.2
  let v := forkDepths T W.holes t.y W.robot t.h t.m t.g
  gridCharge (paymentGrid v (t.h-1) t.base r z t.need)
    (initWidth T W.robot W.holes) B (rows T W.robot W.holes)

theorem one_grid (j : Job T W) (B : Nat) {x : Ticket} (mem : x∈tickets j) (r z : Pay) :
    actualGrid j B x r z≤gridWork T.vertices.length := by
  have w : initWidth T W.robot W.holes≤T.vertices.length := by
    have := (capacity_totals j.vs j.va).1
    unfold initWidth; omega
  have h := (row_small j mem r z true).1
  have g := (row_small j mem r z false).1
  have a := Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_right h 1)
  have b := Nat.mul_le_mul (Nat.add_le_add_right g 1) (Nat.add_le_add_right g 1)
  have c := Nat.le_trans (visit_cap (paymentGrid
    (forkDepths T W.holes x.2.y W.robot x.2.h x.2.m x.2.g) (x.2.h-1) x.2.base r z x.2.need)
    _ B (rows T W.robot W.holes)) (Nat.mul_le_mul (Nat.add_le_add_right w 1) (Nat.add_le_add_right w 2))
  simp only [actualGrid,gridCharge,gridWork,sortCharge,paymentGrid] at *
  omega
#print axioms one_grid

def paymentsCost (j : Job T W) (B : Nat) :=
  ((tickets j).map fun x => (payments.map fun r => (payments.map (actualGrid j B x r)).sum).sum).sum

theorem payments_cap (j : Job T W) (B : Nat) :
    paymentsCost j B≤(tickets j).length*(36*gridWork T.vertices.length) := by
  apply map_cap
  intro x m
  have eq : payments.length=5 := rfl
  refine Nat.le_trans (map_cap _ _ (5*gridWork T.vertices.length) ?_) ?_
  · intro r _
    rw [← eq]
    exact map_cap _ _ _ (fun z _ => one_grid j B m r z)
  · rw [eq]; omega
#print axioms payments_cap
end P2775Temporal.Scan.Phys
