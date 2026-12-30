import UnifiedCppStream
namespace P2775Temporal
namespace Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys

variable {a : ForwardTables} {n j i K H B : Nat} {rs cs : List Layer} {L : Calls}

def scoreAt (a : ForwardTables) (j : Nat) (x : EntryState × Nat) :=
  x.2+a.read j x.1-(x.1.a+x.1.l)-x.1.b.natAbs

def limitAt (a : ForwardTables) (i n : Nat) (p : Trials) (cs : List Layer)
    (cur : Calls) (B : Nat) :=
  let j := i+cs.length-1
  if 80≤n ∧ i=1 ∧ j≥n/8 ∧ ¬cur.isEmpty=true ∧
      ((p.low<2 ∧ B=24*n) ∨ (p.high<3 ∧ B=infCost)) then
    let best := cur.foldl (fun b x => min b (scoreAt a j x)) infCost
    let bound := cppTrialBound n B p best
    if bound<B-n/2 then bound else B
  else B

-- Split the live vector as written prefix, skipped cells and unread suffix.
-- On a keep, write c and move the read cursor past x. No hidden copy of the suffix.
def trimLive (a : ForwardTables) (j C : Nat) : Calls → Calls → Calls → Calls
  | done,_,[] => done
  | done,gap,x::xs =>
    if scoreAt a j x≤C then trimLive a j C (done++[x]) (gap++[x]).tail xs
    else trimLive a j C done (gap++[x]) xs

theorem trim_write (done gap xs : Calls) (x : EntryState × Nat) :
    done.length≤done.length+gap.length ∧
    (done++gap++x::xs)[done.length+gap.length]?=some x ∧
    (done++gap++x::xs).set done.length x=done++[x]++(gap++[x]).tail++xs := by
  refine ⟨Nat.le_add_right _ _,?_,?_⟩
  · rw [← List.length_append,List.getElem?_append_right (Nat.le_refl _)]
    simp
  · induction done with
    | nil => cases gap <;> simp
    | cons y done ih => simp only [List.cons_append,List.length_cons,List.set_cons_succ,ih]
#print axioms trim_write

def Scores (a : ForwardTables) (j : Nat) (rs : List Layer) (cur : Calls) :=
  ∀ x∈cur, scoreAt a j x=cppScore rs x

theorem scores_fold (h : Scores a j rs L) (b : Nat) :
    L.foldl (fun z x => min z (scoreAt a j x)) b=L.foldl (fun z x => min z (cppScore rs x)) b := by
  induction L generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,h x (.head _)]
    exact ih (fun _ m => h _ (.tail _ m)) _
#print axioms scores_fold

theorem scores_trim (h : Scores a j rs L) (done gap : Calls) (C : Nat) :
    trimLive a j C done gap L=done++cppTrim rs C L := by
  induction L generalizing done gap with
  | nil => simp [trimLive,cppTrim]
  | cons x xs ih =>
    have t := ih (fun _ m => h _ (.tail _ m))
    rw [trimLive,cppTrim,h x (.head _)]
    split <;> simp [t]
#print axioms scores_trim

theorem scores_limit (h : Scores a (i+cs.length-1) rs L) (n B : Nat) (p : Trials) :
    limitAt a i n p cs L B=cppLimit i n p cs rs L B := by
  simp only [limitAt,cppLimit,cppBest,scores_fold h]
#print axioms scores_limit

theorem CppAt.scores (f : CppAt n K H i (cs++rs) L)
    (ne : cs≠[]) (pl : ∀ r∈cs, Plain r) (edge : Boundary rs) (bud : B≤infCost)
    (u : Located a n i (cs++rs)) :
    Scores a (i+cs.length-1) rs (switchRow (cppSaved B rs (cppCorridor i n B cs rs L))) := by
  have h : Located a n (i+cs.length-1+1) rs := by
    have := f.pos
    rw [show i+cs.length-1+1=i+cs.length by omega]
    exact u.next
  intro x m
  rw [scoreAt,(h.at_row _ (f.best_columns ne pl edge bud x m).1).2]; rfl
#print axioms CppAt.scores
end Scan
end P2775Temporal
