import TreeLayers
namespace P2775Temporal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
namespace Scan
variable {T : RootedTree} {s i j x z v a m n d : Nat} {A E : Holes} {Q : List ParkEntry}
variable {t : EntryState} {p : Pick} {r : Layer} {rs : List Layer} {need : Bool}

variable {f : Nat → Nat} {xs ys us vs : List Nat} {M : PairList Nat}

def past (f : Nat → Nat) (i : Nat) (x : Nat) := decide (f x≤i)
def balanceAt (f : Nat → Nat) (xs ys : List Nat) (i : Nat) : Int :=
  (xs.countP (past f i) : Int) - ys.countP (past f i)
def lineBill (f : Nat → Nat) (xs ys : List Nat) (n : Nat) :=
  ((List.range' 1 n).map fun i => (balanceAt f xs ys i).natAbs).sum

-- The first edge has already been paid at entry. The last cut is included.
def lineDist (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y => sep (past f (n+1)) x y + lineDist f n x y

theorem line_metric (f : Nat → Nat) (n x z : Nat) :
    lineDist f n x z = net (min n (f x-1)) (min n (f z-1)) := by
  induction n with
  | zero => simp [lineDist,net]
  | succ n ih =>
    rw [lineDist,ih]
    by_cases a : f x≤n+1 <;> by_cases b : f z≤n+1 <;>
      simp [sep,past,a,b,net] <;> omega
#print axioms line_metric

theorem line_real (a : 0<f x) (b : f x≤n) (c : 0<f z) (d : f z≤n) :
    lineDist f n x z = net (f x) (f z) := by
  rw [line_metric]
  unfold net
  omega
#print axioms line_real

theorem line_succ (f : Nat → Nat) (xs ys : List Nat) (n : Nat) :
    lineBill f xs ys (n+1)=lineBill f xs ys n + (balanceAt f xs ys (n+1)).natAbs := by
  simp only [lineBill,List.range'_1_concat,List.map_append,sum_join,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_comm 1 n]
#print axioms line_succ

theorem line_cost_step (f : Nat → Nat) (M : PairList Nat) (n : Nat) :
    cost (lineDist f (n+1)) M =
      cost (lineDist f n) M + cost (sep (past f (n+1))) M := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    cases e
    simp only [cost,lineDist] at *
    omega
#print axioms line_cost_step

theorem line_cut (f : Nat → Nat) (xs ys : List Nat) (i : Nat) :
    (balanceAt f xs ys i).natAbs = net (xs.countP (past f i)) (ys.countP (past f i)) := by
  unfold balanceAt net
  omega
#print axioms line_cut

theorem line_lower (f : Nat → Nat) (M : PairList Nat) (n : Nat) :
    lineBill f (src M) (dst M) n ≤ cost (lineDist f n) M := by
  induction n with
  | zero => simp [lineBill]
  | succ n ih =>
    rw [line_succ,line_cost_step,line_cut]
    exact Nat.add_le_add ih (cut_net _ _)
#print axioms line_lower

end Scan
end P2775Temporal
