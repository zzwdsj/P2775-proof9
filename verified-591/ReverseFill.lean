import LineRows
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
variable {T : RootedTree} {s u i x y z n : Nat} {A : Holes}

-- Right-to-left writes. Each iteration reads the already finalized next cell.
def backFill {α : Type} (init : α) (step : Nat → α → α) : Nat → Nat → Nat → α
  | _,0,_ => init
  | i,k+1,j =>
    let tail := backFill init step (i+1) k
    if j=i then step i (tail (i+1)) else tail j

theorem back_read {α : Type} (a : α) (f : Nat → α → α) (i k j : Nat) (lo : i≤j) :
    backFill a f i k j=if j<i+k then f j (backFill a f i k (j+1)) else a := by
  induction k generalizing i with
  | zero => simp [backFill,Nat.not_lt.mpr lo]
  | succ k ih =>
    by_cases e : j=i
    · subst j
      rw [backFill,backFill,if_pos rfl,if_pos (by omega)]
      simp
    rw [backFill,backFill,if_neg e,if_neg (show j+1≠i by omega),ih _ (by omega)]
    rw [show i+1+k=i+(k+1) by omega]
#print axioms back_read

def suffixCells (D : Nat) (v : Nat → Nat) :=
  backFill 0 (fun i t => t+v i) 0 (D+1)

def tailLayers (r : Nat → Layer) (D i : Nat) :=
  (List.range' i (D+1-i)).map r

theorem suffix_spec (r : Nat → Layer) (D : Nat) (v : Layer → Nat) (i : Nat) :
    suffixCells D (fun j => v (r j)) i=((tailLayers r D i).map v).sum := by
  unfold suffixCells tailLayers
  suffices ∀ k i, D+1-i=k →
      backFill 0 (fun j t => t+v (r j)) 0 (D+1) i=(((List.range' i k).map r).map v).sum from
    this _ i rfl
  intro k
  induction k with
  | zero =>
    intro j e
    rw [back_read _ _ _ _ j (by omega),if_neg (by omega)]
    rfl
  | succ k ih =>
    intro j e
    rw [back_read _ _ _ _ j (by omega),if_pos (by omega),ih _ (by omega),
      List.range'_succ,List.map_cons,List.map_cons,List.sum_cons,Nat.add_comm]
#print axioms suffix_spec

theorem suffix_diff (D i : Nat) (v : Nat → Nat) (h : i≤D) :
    suffixCells D v i-suffixCells D v (i+1)=v i := by
  unfold suffixCells
  rw [back_read _ _ _ _ i (by omega),if_pos (by omega)]
  exact Nat.add_sub_cancel_left _ _
#print axioms suffix_diff

theorem InputTree.suffix_at (I : InputTree) (hs : s<I.n) {l : List Nat}
    (hit : pathFrom I.g I.n I.t s=.hit l) (A : Holes) (v : Layer → Nat) (i : Nat) :
    let D := l.length-1
    let r := cppLayer I.g (listLine l) I.n D A
    suffixCells D (fun j => v (r j)) i=((tailLayers (row I.tree s A) D i).map v).sum := by
  intro D r
  rw [suffix_spec]
  have eq : tailLayers r D i=tailLayers (row I.tree s A) D i := by
    apply List.map_congr_left
    intro j m
    have := List.mem_range'_1.mp m
    exact I.layer_at hs hit (show j≤D by omega) A
  rw [eq]
#print axioms InputTree.suffix_at

theorem InputTree.first_totals (I : InputTree) (hs : s<I.n) {l : List Nat}
    (hit : pathFrom I.g I.n I.t s=.hit l) (A : Holes) (v : Layer → Nat) :
    let r := cppLayer I.g (listLine l) I.n (l.length-1) A
    suffixCells (l.length-1) (fun j => v (r j)) 1=((rows I.tree s A).map v).sum := by
  dsimp only
  rw [I.suffix_at hs hit A v 1]
  simp [tailLayers,(I.found_line hs hit).1,rows]
#print axioms InputTree.first_totals
end Scan
end P2775Temporal
