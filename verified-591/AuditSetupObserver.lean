import LastCoverGap
namespace P2775Temporal.Scan.FinalIntegration.LastCover
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushRearSafe RushFrontSafe
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World}

-- One source-only range-base read before each execution of sideOps.
def observedSide (I : InputTree) (l : List Nat) (A : Holes) (i : Nat) : Reel :=
  see 342 .fetch [i,listLine l i] ++ keep (sideOps I l A i)

@[simp] theorem observed_side_view (I : InputTree) (l : List Nat) (A : Holes) (i : Nat) :
    view (observedSide I l A i)=sideOps I l A i := by
  simp [observedSide]

theorem observed_side_safe (b : Board I W) {i : Nat} (le : i≤(tab I W).D) :
    Index i (line I W).length ∧ Index (listLine (line I W) i) I.n ∧
    (line I W)[i]?=some (listLine (line I W) i) ∧
    view (observedSide I (line I W) W.holes i)=sideOps I (line I W) W.holes i ∧
    extra (observedSide I (line I W) W.holes i)=[⟨342,.fetch,[i,listLine (line I W) i]⟩] := by
  have idx := on_line b le
  have lt : i<(line I W).length := by have h := idx.1; unfold Index at h; omega
  refine ⟨idx.1,idx.2,?_,observed_side_view ..,?_⟩
  · unfold listLine; rw [List.getElem?_eq_getElem lt]; rfl
  · suffices e : ∀ xs : Log,extra (keep xs)=[] by
      have cat (x y : Reel) : extra (x++y)=extra x++extra y := List.filterMap_append
      rw [observedSide,cat,e]; rfl
    intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih

def setupHeader (a : ForwardTables) : Log :=
  [.vector "side" (.make (a.D+1)),.vector "tasks" (.make (a.D+2)),
   .vector "holes" (.make (a.D+2))]

def setupTail (a : ForwardTables) : Log :=
  let K := a.count targets 1
  let H := a.count holes 1
  [.read "tasks" 1 K,.read "holes" 1 H,.calc "stride" [K+H+1],
   .vector "where" (.make (2*(K+1)*(K+H+1))),.test "n>=80" (decide (80≤a.n))] ++
  if 80≤a.n then
    [.calc "taskLB.assign" [a.D+1,a.n+1],.calc "holeLB.assign" [a.D+1,a.n+1]] ++
    (List.range a.D).reverse.flatMap (tableOps a)
  else []

def setupObserved (I : InputTree) (l : List Nat) (A : Holes) : Reel :=
  let a := I.tables l A
  keep (setupHeader a) ++
  (List.range (a.D+1)).reverse.flatMap (observedSide I l A) ++ keep (setupTail a)

@[simp] theorem setup_observed_view (I : InputTree) (l : List Nat) (A : Holes) :
    view (setupObserved I l A)=setup I l A := by
  simp only [setupObserved,view_cat,view_keep,view_many,observed_side_view,setup,setupHeader,setupTail,List.append_assoc]

theorem setup_observed_cut (I : InputTree) (l : List Nat) (A : Holes) {p q : List Nat}
    {i : Nat} (cut : (List.range ((I.tables l A).D+1)).reverse=p++i::q) :
    setupObserved I l A =
      (keep (setupHeader (I.tables l A))++p.flatMap (observedSide I l A)) ++
      see 342 .fetch [i,listLine l i] ++ keep (sideOps I l A i) ++
      (q.flatMap (observedSide I l A)++keep (setupTail (I.tables l A))) := by
  rw [setupObserved,cut]
  simp only [List.flatMap_append,List.flatMap_cons,observedSide,List.append_assoc]
  -- No control or value state is changed.

noncomputable def prepObserved (I : InputTree) (W : World) : Reel :=
  beginSrc I W ++ setupObserved I (line I W) W.holes ++
  test 363 [I.n,80] (decide (80≤I.n)) ++
  (if 80≤I.n then test 363 [0] true else []) ++
  see 363 .store [if 80≤I.n then I.n else infCost]

theorem prep_observed_view (I : InputTree) (W : World) :
    view (prepObserved I W)=view (prepSrc I W) := by
  simp only [prepObserved,prepSrc,view_cat,setup_observed_view,view_keep]

noncomputable def sourceObserved (b : Board I W) (v : Int) (out : String) : Reel :=
  (if f : W.holes W.robot=true then
    if (line I W).all W.holes then beginSrc I W else
    if ne : W.robot≠I.t then
      prepObserved I W ++ (roundsUsed (b.job f ne)).flatMap (passSrc (b.job f ne) (I.tables (line I W) W.holes))
    else []
  else marks (inputArgs I W) ++ keep [.read "h[s]" W.robot 0]) ++ finalSrc v out

theorem source_observed_view (b : Board I W) {es v out} (run : Executes b zeroed es v out) :
    view (capacityPass dpStart (sourceObserved b v out))=es := by
  rw [cap_view,← source_view b run]
  unfold sourceObserved source
  rw [view_cat,view_cat]
  split <;> rename_i f
  · split <;> rename_i g
    · rfl
    · split <;> rename_i h
      · rw [view_cat,view_cat,prep_observed_view]
      · rfl
  · rfl

#print axioms observed_side_view
#print axioms observed_side_safe
#print axioms setup_observed_view
#print axioms setup_observed_cut
#print axioms prep_observed_view
#print axioms source_observed_view
end P2775Temporal.Scan.FinalIntegration.LastCover

