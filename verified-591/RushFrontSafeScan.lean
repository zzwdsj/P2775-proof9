import FinalIntegrationVerifiedOwners
namespace P2775Temporal.Scan.FinalIntegration.RushFrontSafe
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}
variable {n K H i j B C : Nat} {rs cs : List Layer} {raw L : Calls}

def loadScore (a : ForwardTables) (j i : Nat) (x : Item) : Log :=
  [.arg "cur[i]" x,.calc "k" [i,(x.1.a+x.1.l:Nat)],probeLB a j x.1,.calc "score" (scoreArgs a j x)]

-- Each transition consumes the actual read, arithmetic, and decision before recursion.
def Trimming (a : ForwardTables) (j C size : Nat) : Calls → Calls → Calls → Log → Prop
  | done,gap,[],es => done.length+gap.length=size ∧ done.length≤size ∧
      Machine done.length ∧ es=[.test "score.range" false]
  | done,gap,x::xs,es =>
    let i := done.length+gap.length
    let c := done.length
    let mem := done++gap++x::xs
    Index i size ∧ mem[i]?=some x ∧ c≤i ∧ i+1≤size ∧
    if scoreAt a j x≤C then
      Index c size ∧ Machine ((c:Int)+1) ∧ c+1≤i+1 ∧
      mem.set c x=(done++[x])++(gap++[x]).tail++xs ∧
      ∃ t, es=loadScore a j i x++[.calc "cur[c++]=cur[i]" [c,i]]++t ∧
        Trimming a j C size (done++[x]) (gap++[x]).tail xs t
    else ∃ t, es=loadScore a j i x++[.test "score<=budget" false]++t ∧
        Trimming a j C size done (gap++[x]) xs t

theorem tail_iff (p e s : Log) (Q : Prop) :
    (∃ t, e=p++t ∧ Q ∧ t=s) ↔ Q ∧ e=p++s := by
  constructor
  · rintro ⟨t,h,q,rfl⟩; exact ⟨q,h⟩
  · rintro ⟨q,h⟩; exact ⟨_,h,q,rfl⟩
#print axioms tail_iff

theorem trim_iff (size : Nat) (done gap xs : Calls) (es : Log) :
    Trimming a j C size done gap xs es ↔ TrimReads a j C size done gap xs ∧
      es=scanScores a j (some C) xs (done.length+gap.length) done.length := by
  induction xs generalizing done gap es with
  | nil => simp [Trimming,TrimReads,scanScores,and_assoc]
  | cons x xs ih =>
    rw [Trimming,TrimReads,scanScores]
    split
    · have len : (done++[x]).length+(gap++[x]).tail.length=done.length+gap.length+1 := by
        simp; omega
      simp only [ih,len,and_assoc,tail_iff,loadScore,scoreArgs]
      <;> simp
    · have len : done.length+(gap++[x]).length=done.length+gap.length+1 := by simp [Nat.add_assoc]
      simp only [ih,len,and_assoc,tail_iff,loadScore,scoreArgs]
#print axioms trim_iff

def BestRun (a : ForwardTables) (j size : Nat) : Calls → Nat → Nat → Log → Nat → Prop
  | [],i,b,es,z => i=size ∧ Machine b ∧ es=[.test "score.range" false] ∧ z=b
  | x::xs,i,b,es,z =>
    let d := min b (scoreAt a j x)
    Index i size ∧ Machine ((i:Int)+1) ∧ Machine b ∧ Machine d ∧
      ∃ t, es=loadScore a j i x++[.calc "best" [b,d]]++t ∧ BestRun a j size xs (i+1) d t z

theorem best_iff (size : Nat) (xs : Calls) (i b : Nat) (es : Log) (z : Nat)
    (len : i+xs.length=size) (cap : size≤36000000) (low : b≤infCost) :
    BestRun a j size xs i b es z ↔ es=scanScores a j none xs i b ∧
      z=xs.foldl (fun c x => min c (scoreAt a j x)) b := by
  have mb : Machine b := by unfold infCost at low; unfold Machine; omega
  induction xs generalizing i b es with
  | nil => simp [BestRun,scanScores,mb,← len]
  | cons x xs ih =>
    rw [List.length_cons] at len
    let d := min b (scoreAt a j x)
    have bd : d≤infCost := Nat.le_trans (Nat.min_le_left ..) low
    have md : Machine d := by unfold infCost at bd; unfold Machine; omega
    have ix : Index i size := by unfold Index; omega
    have inc : Machine ((i:Int)+1) := by unfold Machine; omega
    rw [BestRun,scanScores,List.foldl_cons]
    change (_ ∧ _ ∧ _ ∧ Machine d ∧ _) ↔ _
    have ce : ((min b (scoreAt a j x):Nat):Int)=min (b:Int) (scoreAt a j x) := by omega
    simp only [ix,inc,mb,md,true_and,ce]
    constructor
    · rintro ⟨t,rfl,ht⟩
      obtain ⟨rfl,e⟩ := (ih (i+1) d t (by omega) bd md).mp ht
      exact ⟨rfl,e⟩
    · rintro ⟨rfl,e⟩
      exact ⟨_,rfl,(ih (i+1) d _ (by omega) bd md).mpr ⟨rfl,e⟩⟩
#print axioms best_iff

def ScoreSteps (a : ForwardTables) (n K H : Nat) (v : Part) := match v with
  | .co i B p cs tail L =>
    let j := i+cs.length-1
    let cur := outputRows i n B cs tail L
    let C := limitAt a i n p cs cur B
    let best := cur.foldl (fun b x => min b (scoreAt a j x)) infCost
    (scoreGate i n p cs cur B=true →
      ∃ l r, limitOps a i n p cs cur B=l++scanScores a j none cur 0 infCost++r ∧
        BestRun a j cur.length cur 0 infCost (scanScores a j none cur 0 infCost) best) ∧
    (C<B → ∃ l, expand a zeroed n K H v=l++scanScores a j (some C) cur 0 0++
      [Op.vector "cur" (.resize (cur.filter fun x => decide (scoreAt a j x≤C)).length)] ∧
      Trimming a j C cur.length [] [] cur (scanScores a j (some C) cur 0 0))
  | _ => True

theorem score_steps {v : Part} (ok : checked a n K H v) (ev : ScoreEvents a n K H v) :
    ScoreSteps a n K H v := by
  cases v with
  | stop | last | st => trivial
  | co i B p cs tail L =>
    let cur := outputRows i n B cs tail L
    have cap : cur.length≤36000000 := ok.2.2.2.1.1.2.2.1
    constructor
    · intro g
      obtain ⟨e,f,h,k,u⟩ := of_decide_eq_true g
      simp only [limitOps,if_pos (show 80≤n ∧ i=1 ∧ i+cs.length-1≥n/8 ∧ ¬(outputRows i n B cs tail L).isEmpty=true
        from ⟨e,f,h,k⟩),if_pos u]
      exact ⟨_,_,rfl,(best_iff _ cur 0 infCost _ _ (by simp) cap (by exact Nat.le_refl _)).mpr ⟨rfl,rfl⟩⟩
    · intro lt
      obtain ⟨r,l,e,_⟩ := ev.2.2 lt
      exact ⟨l,e,(trim_iff ..).mpr ⟨r,rfl⟩⟩
#print axioms score_steps

end P2775Temporal.Scan.FinalIntegration.RushFrontSafe
