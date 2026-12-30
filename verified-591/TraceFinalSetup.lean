import TraceFinalRear
namespace P2775Temporal.Scan.TraceFinal
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

def visitNext (p : Nat) (f : Nat → Run Search) : List Nat → Run Search
  | [] => ([.test "path.range" false],.miss)
  | v::vs =>
    pre [.test "v!=p" (decide (v≠p))] <|
    if v=p then visitNext p f vs else
      let q := f v
      match q.2 with
      | .miss => pre q.1 (visitNext p f vs)
      | _ => q

theorem visit_val (p : Nat) (f : Nat → Run Search) (xs : List Nat) :
    (visitNext p f xs).2=visit (fun v => (f v).2) (xs.filter (· != p)) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v=p
    · simp [visitNext,pre,h,ih]
    rw [visitNext,List.filter_cons_of_pos (by simpa using h),visit]
    simp only [pre,if_neg h]
    cases e : (f v).2 <;> simp only [pre,ih,e]
#print axioms visit_val

def path (g : Nat → List Nat) (t : Nat) : Nat → Nat → Nat → List Nat → Run Search
  | 0,_,_,_ => ([],.exhausted)
  | k+1,u,p,stk =>
    let es : Log := [.calc "path" [u,p],.vector "line" (.push stk.length),.test "u==t" (decide (u=t))]
    if u=t then (es,.hit (stk++[u])) else
      let q := visitNext p (fun v => path g t k v u (stk++[u])) (g u)
      (es++q.1++(match q.2 with
        | .miss => [.vector "line" (.resize stk.length)]
        | _ => []),q.2)

theorem path_val (g : Nat → List Nat) (t k u p : Nat) (stk : List Nat) :
    (path g t k u p stk).2=cppPath g t k u p stk := by
  induction k generalizing u p stk with
  | zero => rfl
  | succ k ih =>
    rw [path,cppPath]
    split
    · rfl
    simp only [visit_val,ih]
#print axioms path_val

def allFree (A : Holes) : List Nat → Run Bool
  | [] => ([.test "all_of.end" true],true)
  | u::us =>
    pre [.read "h" u (A u).toNat] (if A u then allFree A us else ([],false))

theorem all_val (A : Holes) (l : List Nat) : (allFree A l).2=l.all A := by
  induction l with
  | nil => rfl
  | cons u us ih => cases e : A u <;> simp [allFree,pre,e,ih]
#print axioms all_val

theorem suffix_write (a : ForwardTables) (v : Layer → Nat) {i : Nat} (h : i≤a.D) :
    a.count v i=a.count v (i+1)+v (a.layer i) := by
  unfold ForwardTables.count suffixCells
  rw [back_read _ _ _ _ i (by omega),if_pos (by omega)]
#print axioms suffix_write

theorem first_col (n D : Nat) (cap : Nat → Nat) (i : Nat) : fillLB n D cap i 0=0 := by
  have z (c : Nat) (b : Nat → Nat) (k : Nat) : writeLB c b k 0=0 := by
    induction k <;> simp_all [writeLB]
  unfold fillLB
  rw [back_read _ _ _ _ i (by omega)]
  split
  · apply z
  · rfl
#print axioms first_col

theorem table_write {n D i q : Nat} (cap : Nat → Nat) (row : i<D) (col : q≤n) :
    fillLB n D cap i q=q+fillLB n D cap (i+1) (q-cap i) := by
  have z := first_col n D cap (i+1)
  unfold fillLB at *
  rw [back_read _ _ _ _ i (by omega),if_pos (by omega),write_read _ _ z _ _ col]
#print axioms table_write

def tableOps (a : ForwardTables) (i : Nat) : Log :=
  let T := roomAt a.D a.layer targets false
  let H := roomAt a.D a.layer holes true
  let t := fillLB a.n a.D T
  let h := fillLB a.n a.D H
  [.read "tasks" (i+1) (a.count targets (i+1)),.read "tasks" (i+2) (a.count targets (i+2)),
   .read "holes" (i+1) (a.count holes (i+1)),.read "holes" (i+2) (a.count holes (i+2)),
   .calc "T H" [T i,H i]] ++
  (List.range' 1 a.n).flatMap (fun (q : Nat) =>
    [Op.lower [(.task (i+1) (q-T i),t (i+1) (q-T i))],
     .calc "taskLB.write" [i,q,t i q],
     .lower [(.hole (i+1) (q-H i),h (i+1) (q-H i))],
     .calc "holeLB.write" [i,q,h i q]]) ++ [.test "q<=n" false]

def sideOps (I : InputTree) (l : List Nat) (A : Holes) (i : Nat) : Log :=
  let a := I.tables l A
  let u := listLine l i
  (I.g u).flatMap (fun v =>
    (if i=0 then [] else [Op.read "line" (i-1) (listLine l (i-1))]) ++
    if i≠0 ∧ v=listLine l (i-1) then [] else
      (if i=a.D then [] else [.read "line" (i+1) (listLine l (i+1))]) ++
      if i≠a.D ∧ v=listLine l (i+1) then [] else collect I.g A I.n v u 1) ++
  [.read "tasks" (i+1) (a.count targets (i+1)),.write "tasks" i (a.count targets i),
   .read "holes" (i+1) (a.count holes (i+1)),.read "h" u (A u).toNat,
   .write "holes" i (a.count holes i)]

def setup (I : InputTree) (l : List Nat) (A : Holes) : Log :=
  let a := I.tables l A
  let K := a.count targets 1
  let H := a.count holes 1
  [.vector "side" (.make (a.D+1)),.vector "tasks" (.make (a.D+2)),
    .vector "holes" (.make (a.D+2))] ++
  (List.range (a.D+1)).reverse.flatMap (sideOps I l A) ++
  [.read "tasks" 1 K,.read "holes" 1 H,.calc "stride" [K+H+1],
   .vector "where" (.make (2*(K+1)*(K+H+1))),.test "n>=80" (decide (80≤a.n))] ++
  if 80≤a.n then
    [.calc "taskLB.assign" [a.D+1,a.n+1],.calc "holeLB.assign" [a.D+1,a.n+1]] ++
    (List.range a.D).reverse.flatMap (tableOps a)
  else []

end P2775Temporal.Scan.TraceFinal
