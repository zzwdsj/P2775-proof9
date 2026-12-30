import MainCppTerminal
import RetryState
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

variable {rs cs : List Layer} {i n B : Nat}

def cppScore (rs : List Layer) (x : EntryState × Nat) :=
  let k := x.1.a+x.1.l
  x.2+lower rs x.1-k-x.1.b.natAbs

theorem cpp_score (rs : List Layer) (x : EntryState × Nat) :
    cppScore rs x=x.2+lower rs x.1-cut x.1 := by
  simp only [cppScore,cut]
  omega
#print axioms cpp_score

theorem cpp_score_signed (ne : rs≠[]) (x : EntryState × Nat) :
    (x.2:Int)+lower rs x.1-(x.1.a+x.1.l:Nat)-x.1.b.natAbs=↑(cppScore rs x) := by
  have a := lower_cut x.1 ne
  unfold cut at a
  simp only [cppScore]
  omega
#print axioms cpp_score_signed

def cppBest (rs : List Layer) (cur : Calls) :=
  cur.foldl (fun b x => min b (cppScore rs x)) infCost

theorem cpp_best (rs : List Layer) (cur : Calls) :
    cppBest rs cur=bestCost (cur.map fun (t,c) => c+lower rs t-cut t) := by
  simp only [cppBest,cpp_score,bestCost,List.foldl_map]
#print axioms cpp_best

-- Sequential keep/drop decisions, preserving the order of the surviving prefix.
def cppTrim (rs : List Layer) (C : Nat) : Calls → Calls
  | [] => []
  | x::xs => if cppScore rs x≤C then x::cppTrim rs C xs else cppTrim rs C xs

theorem cpp_trim (rs : List Layer) (C : Nat) (cur : Calls) :
    cppTrim rs C cur=reduceCalls cur rs C := by
  induction cur with
  | nil => rfl
  | cons x xs ih =>
    rw [cppTrim,ih]
    simp only [cpp_score,reduceCalls,List.filter_cons,decide_eq_true_eq]
#print axioms cpp_trim

def cppTrialBound (n B : Nat) (p : Trials) (best : Nat) :=
  let high := decide (B=infCost)
  let trial := if high then p.high else p.low
  let delta := if trial=0 then n else if trial=1 then 3*n/2 else 3*n
  let floor := if high then max (24*n+1) (p.lastHigh+n/2) else max (6*n+1) (p.lastLow+n/2)
  max floor (best+delta)

theorem cpp_trial_bound (n B : Nat) (p : Trials) (best : Nat) :
    cppTrialBound n B p best=
      if B=infCost then adaptBound n p.high p.lastHigh best true
      else adaptBound n p.low p.lastLow best false := by
  by_cases e : B=infCost <;> simp [cppTrialBound,adaptBound,e]
#print axioms cpp_trial_bound

def cppLimit (i n : Nat) (p : Trials) (cs rs : List Layer) (cur : Calls) (B : Nat) :=
  let j := i+cs.length-1
  if 80≤n ∧ i=1 ∧ j≥n/8 ∧ ¬cur.isEmpty=true ∧
      ((p.low<2 ∧ B=24*n) ∨ (p.high<3 ∧ B=infCost)) then
    let bound := cppTrialBound n B p (cppBest rs cur)
    if bound<B-n/2 then bound else B
  else B

theorem cpp_limit (o : Consecutive i cs) (ne : cs≠[]) (n : Nat) (p : Trials)
    (rs : List Layer) (cur : Calls) (B : Nat) :
    cppLimit i n p cs rs cur B=cppPolicy n p cs rs cur B := by
  have head : cs.head?.map Layer.idx=some i := by
    cases cs with
    | nil => contradiction
    | cons r cs => simp [(consecutive_cons.mp o).1]
  have g : (80≤n ∧ i=1 ∧ i+cs.length-1≥n/8 ∧ ¬cur.isEmpty=true ∧
      ((p.low<2 ∧ B=24*n) ∨ (p.high<3 ∧ B=infCost))) ↔
      (80≤n ∧ cs.head?.map Layer.idx=some 1 ∧ n/8≤cs.length ∧ cur.length>0 ∧
      ((p.low<2 ∧ B=24*n) ∨ (p.high<3 ∧ B=infCost))) := by
    rw [head]
    cases cur <;> simp only [List.isEmpty_nil,List.isEmpty_cons,List.length_nil,List.length_cons,
      Option.some.injEq] <;> simp <;> omega
  simp only [cppLimit,cppPolicy,g,cpp_trial_bound,cpp_best]
#print axioms cpp_limit

theorem cpp_limit_le (i n : Nat) (p : Trials) (cs rs : List Layer) (cur : Calls) (B : Nat) :
    cppLimit i n p cs rs cur B≤B := by
  unfold cppLimit
  dsimp only
  split <;> first | omega | split <;> omega
#print axioms cpp_limit_le

theorem cpp_limit_late (later : 1<i) (n : Nat) (p : Trials)
    (cs rs : List Layer) (cur : Calls) (B : Nat) :
    cppLimit i n p cs rs cur B=B := by
  simp [cppLimit,show i≠1 by omega]
#print axioms cpp_limit_late
end Scan
end P2775Temporal
