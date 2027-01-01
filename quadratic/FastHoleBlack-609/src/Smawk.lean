import Fill
import Compress
import Bounds
namespace Round2
open Audit Audit.Stack

def active (A : Matrix) (step : Nat) : Matrix := fun i => A ((i+1)*step-1)

theorem double_step (A : Matrix) (s : Nat) : active A (2*s) = odd (active A s) := by
  funext i j
  simp only [active,odd]
  rw [show 2*i+1+1=(i+1)*2 by omega,Nat.mul_assoc]

theorem odd_tm {A : Matrix} (h : TM A) : TM (odd A) := by
  intro i r j k le lt win
  exact h (2*i+1) (2*r+1) j k (by omega) lt win

theorem child_lift {A : Matrix} {n : Nat} {cols : Cols} {r : Red} (non : cols ≠ [])
    (sorted : asc cols) (red : Reduced A n cols r) {out : Cols}
    (child : Answers (odd A) (InCols r.st.reverse) 0 (n/2) out) :
    Answers (odd A) (InCols cols) 0 (n/2) out := by
  refine ⟨child.size,?_⟩
  intro i x h
  have hi : i < out.length := (List.getElem?_eq_some_iff.mp h).choose
  rw [child.size] at hi
  obtain ⟨w,b⟩ := left_exists A (2*(0+i)+1) cols non sorted
  have m := red.keep _ _ (by omega) b
  have q : Left (odd A) (InCols r.st.reverse) (0+i) w :=
    restrict_left (D := InCols r.st.reverse) red.sub b m
  have e := left_unique (child.row i x h) q
  subst x
  exact b

structure Run where
  out : Cols
  cmp : Nat
  scans : Nat
  deriving Repr

-- AF.cpp 24-48. n = active rank count. visit with n=0 does no work.
-- The odd child reads original column identifiers. No recursive oracle closure.
def visit (A : Matrix) (step n : Nat) (cols : Cols) : Run :=
  if n = 0 then ⟨[],0,0⟩ else
    let a := active A step
    let r := compress a n 0 [] cols
    let st := r.st.reverse
    let child := visit A (2*step) (n/2) st
    let f := fill a n 0 st child.out
    ⟨f.out, r.pops+r.stops+f.moves+child.cmp, n+cols.length+r.height+child.scans⟩
termination_by n
decreasing_by omega

structure Certified (A : Matrix) (n : Nat) (cols : Cols) (v : Run) : Prop where
  answers : Answers A (InCols cols) 0 n v.out
  trace : Trace n cols.length v.cmp v.scans

theorem visit_ok (A : Matrix) (step n : Nat) (cols : Cols)
    (tm : TM (active A step)) (non : cols ≠ []) (sorted : asc cols) :
    Certified (active A step) n cols (visit A step n cols) := by
  induction n using Nat.strongRecOn generalizing step cols with
  | ind n ih =>
    rw [visit]
    split
    next zero =>
      subst n
      exact ⟨⟨rfl,by simp⟩, Trace.nil _⟩
    next nz =>
      let a := active A step
      let r := compress a n 0 [] cols
      let v := visit A (2*step) (n/2) r.st.reverse
      let f := fill a n 0 r.st.reverse v.out
      have red : Reduced a n cols r := reduced tm (by omega) non sorted
      have child : Certified (odd a) (n/2) r.st.reverse v := by
        have hh : TM (active A (2*step)) := by rw [double_step]; exact odd_tm tm
        have t := ih (n/2) (by omega) (2*step) _ hh red.non red.order
        rw [double_step] at t
        exact t
      have lifted := child_lift non sorted red child.answers
      obtain ⟨good,charge⟩ := fill_ok tm cols non sorted n 0 _ _ lifted red.order red.sub
        (fun i w _ hi b => red.keep i w (by omega) b)
      have moves : f.moves ≤ r.st.reverse.length := by
        change f.moves + f.rest.length = r.st.reverse.length at charge
        omega
      refine ⟨good,?_⟩
      change Trace n cols.length (r.pops+r.stops+f.moves+v.cmp)
        (n+cols.length+r.height+v.scans)
      rw [red.height]
      exact Trace.visit red.cap red.pops red.stops moves child.trace

theorem range_sorted (m : Nat) : asc (List.range m) := by
  induction m with
  | zero => simp [asc]
  | succ m ih =>
    rw [List.range_succ]
    exact asc_snoc ih (fun _ h => List.mem_range.mp h)

-- Only the finite rectangle is assumed. The view is an identity in bounds.
def RectTM (A : Matrix) (n m : Nat) : Prop :=
  ∀ i r j k, i ≤ r → r < n → j < k → k < m →
    A i k < A i j → A r k < A r j

def view (A : Matrix) (n m : Nat) : Matrix :=
  fun i j => A (min i (n-1)) (min j (m-1))

theorem view_tm {A : Matrix} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (h : RectTM A n m) : TM (view A n m) := by
  intro i r j k ir jk win
  unfold view at *
  by_cases e : min j (m-1) = min k (m-1)
  · rw [e] at win
    omega
  · exact h _ _ _ _ (by omega) (by omega) (by omega) (by omega) win

theorem view_eq {A : Matrix} {n m i j : Nat} (hi : i < n) (hj : j < m) :
    view A n m i j = A i j := by
  simp [view,Nat.min_eq_left (show i ≤ n-1 by omega),Nat.min_eq_left (show j ≤ m-1 by omega)]

-- L21-23,48-49 with selectRows' empty guard at L56.
def minima (A : Matrix) (n m : Nat) : Run :=
  if n = 0 ∨ m = 0 then ⟨[],0,0⟩ else visit (view A n m) 1 n (List.range m)

theorem empty_guard (A : Matrix) (n m : Nat) (h : n = 0 ∨ m = 0) :
    minima A n m = ⟨[],0,0⟩ := by simp [minima,h]

theorem minima_ok {A : Matrix} {n m : Nat} (h : RectTM A n m) (hm : 0 < m) :
    Answers A (fun j => j < m) 0 n (minima A n m).out ∧
    Trace n m (minima A n m).cmp (minima A n m).scans := by
  by_cases z : n = 0
  · subst n
    rw [empty_guard _ _ _ (Or.inl rfl)]
    exact ⟨⟨rfl,by simp⟩,Trace.nil _⟩
  let B := view A n m
  have v := view_tm (by omega) hm h
  have a : active B 1 = B := by funext i j; simp [active]
  have vt : TM (active B 1) := by rw [a]; exact v
  have ne : List.range m ≠ [] := by
    intro e
    have := congrArg List.length e
    simp at this
    omega
  have cert := visit_ok B 1 n _ vt ne (range_sorted m)
  rw [a] at cert
  unfold minima
  rw [if_neg (by omega : ¬(n = 0 ∨ m = 0))]
  have tr := cert.trace
  rw [List.length_range] at tr
  refine ⟨⟨cert.answers.size,?_⟩,tr⟩
  intro i w eq
  have row := cert.answers.row i w eq
  have hi := (List.getElem?_eq_some_iff.mp eq).choose
  rw [cert.answers.size] at hi
  have bound : 0+i < n := by omega
  have hw := List.mem_range.mp row.1
  refine ⟨hw,?_⟩
  intro k hk
  have q := row.2 k (List.mem_range.mpr hk)
  unfold B at q
  rw [view_eq bound hw,view_eq bound hk] at q
  exact q

theorem minima_linear {A : Matrix} {n m : Nat} (h : RectTM A n m) :
    2*(minima A n m).cmp ≤ 4*m+12*n ∧ (minima A n m).scans ≤ m+6*n := by
  by_cases e : m = 0
  · rw [empty_guard _ _ _ (Or.inr e)]
    simp
  · have := linear (minima_ok h (by omega)).2
    omega

#print axioms double_step
#print axioms odd_tm
#print axioms child_lift
#print axioms visit_ok
#print axioms range_sorted
#print axioms view_tm
#print axioms view_eq
#print axioms empty_guard
#print axioms minima_ok
#print axioms minima_linear
end Round2
