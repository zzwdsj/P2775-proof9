import FinalRushLifeBins
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem note_at (key : Seed → TraceFinal.Key) (es : Log) (xs : List Action) (seen : List TraceFinal.Key)
    (m : Sum.inl es∈xs) : Event.note es∈events key seen xs := by
  induction xs generalizing seen with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp m with e|e
    · subst x
      exact .head _
    cases x <;> exact .tail _ (ih _ e)
#print axioms note_at

def deepLog (j : Job T W) (v : Nat) :=
  let z := endpoint j.adj W.robot v
  chainOps j.adj.g W.holes true W.robot ⟨0,0,0⟩ (z.path++[z.node]) ++
    (rootTrace j.adj W.holes "other" W.robot (some v)).flatMap (markOp W.holes) ++
    [.vector "seen" (.make 0)]

theorem deep_note (j : Job T W) (a : ForwardTables) {v} (m : v∈j.adj.kids W.robot)
    (g : 3≤(j.adj.g (endpoint j.adj W.robot v).node).length) :
    Event.note (deepLog j v)∈traceKeys j a ∧ startsSet (deepLog j v)=true := by
  have e := (root_life j "other" W.robot (some v) j.vs j.ns).1
  constructor
  · apply note_at
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨v,m,?_⟩
    unfold deepStage
    dsimp only
    rw [show decide (3≤(j.adj.g (j.adj.cppLocate (T.vertices.length+1-T.dep v) [] W.robot v).node).length)=true
      from decide_eq_true g,if_pos rfl]
    rw [deepLog]
    simp only [e,List.append_assoc]
    exact .head _
  · simp [deepLog,startsSet]
#print axioms deep_note

def Other (j : Job T W) (a : ForwardTables) (B v : Nat) :=
  let t := rootTrace j.adj W.holes "other" W.robot (some v)
  GroupRun T.vertices.length W.holes t ∧
  ∃ w∈pages [] (traceKeys j a), w.now=.note (deepLog j v) ∧
    ∃ x y : List Span, (woven j a B).map Interval.span=x++
      [.beginObj "other",.pay (.raw (notes (deepLog j v))),.beginObj "seen"]++
      (if nextCandidate w.later then [] else [.endObj "seen",.endObj "other"])++y

theorem leaf_cut (j : Job T W) (a : ForwardTables) (B : Nat) {w}
    (m : w∈pages [] (traceKeys j a)) :
    ∃ x y, (woven j a B).map Interval.span=x++leaf j a B w++y := by
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp m
  rw [woven,(schedule_eq ..).1,entrySpans,e,List.flatMap_append,List.flatMap_cons]
  exact ⟨Span.pay (.raw (directCode j a B)) :: l.flatMap (leaf j a B),r.flatMap (leaf j a B),by simp [directCode,List.append_assoc]⟩
#print axioms leaf_cut

theorem other_live (j : Job T W) (h : SeenScopes j a) (B : Nat) {v}
    (m : v∈j.adj.kids W.robot) (g : 3≤(j.adj.g (endpoint j.adj W.robot v).node).length) :
    Other j a B v := by
  obtain ⟨note,start⟩ := deep_note j a m g
  rw [← (pages_exact [] (traceKeys j a)).1] at note
  obtain ⟨w,mw,eq⟩ := List.mem_map.mp note
  obtain ⟨x,y,e⟩ := leaf_cut j a B mw
  refine ⟨group_run (h.2.2 v m g),w,mw,eq,x,y,?_⟩
  rw [e,leaf,eq]
  simp only [prologue,start,if_true,List.append_assoc]
#print axioms other_live

def Branches (j : Job T W) (a : ForwardTables) (B : Nat) :=
  (∀ v∈j.adj.kids W.robot, 3≤(j.adj.g (endpoint j.adj W.robot v).node).length → Other j a B v) ∧
  ∀ w∈pages [] (traceKeys j a), ∀ z b, w.now=.emplace z b →
    YLife j z b ∧ ∃ x y, (woven j a B).map Interval.span=x++leaf j a B w++y

theorem branches (j : Job T W) (h : SeenScopes j a) (B : Nat) : Branches j a B := by
  refine ⟨fun _ m g => other_live j h B m g,?_⟩
  intro w m z b e
  have eq := (pages_exact [] (traceKeys j a)).2 w m
  rw [List.nil_append,e] at eq
  exact ⟨y_life j h eq,leaf_cut j a B m⟩
#print axioms branches

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
