import FinalIntegrationFork
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

inductive Event where
  | note (es : Log)
  | emplace (z : Seed) (fresh : Bool)

def events (key : Seed → TraceFinal.Key) : List TraceFinal.Key → List Action → List Event
  | _,[] => []
  | seen,.inl es::xs => .note es::events key seen xs
  | seen,.inr z::xs =>
    .emplace z (decide (key z∉seen)) ::
      events key (if key z∈seen then seen else key z::seen) xs

def compile (j : Job T W) (body : Seed → Code) : Event → Code
  | .note es => notes es
  | .emplace z fresh =>
    let b := seedVectors j z
    let u := (invocation z).center W.robot
    notes (collectRoots j.adj W.holes "inner" (tip z) none ++
      [.key (invocation z) b.bit b.yo b.yf fresh]) ++
    if fresh then notes (collectRoots j.adj W.holes "peer" u (some (tip z))) ++ body z else []

def selected (all : Bool) : Event → Option Seed
  | .note _ => none
  | .emplace z fresh => if all || fresh then some z else none

theorem dispatch_eq (j : Job T W) (body : Seed → Code) (seen : List TraceFinal.Key) (xs : List Action) :
    let key := j.adj.seenKey W.holes
    let es := events key seen xs
    es.flatMap (compile j body)=dispatch j.adj W.robot W.holes body seen xs ∧
    es.filterMap (selected true)=TraceFinal.seeds xs ∧
    es.filterMap (selected false)=firstOnly key seen (TraceFinal.seeds xs) := by
  intro key
  induction xs generalizing seen with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e xs ih =>
    cases e with
    | inl l =>
      have h : TraceFinal.seeds (.inl l::xs)=TraceFinal.seeds xs := rfl
      simp only [events,dispatch,List.flatMap_cons,compile,List.filterMap_cons,selected,h,ih,true_and]
    | inr z =>
      have h : TraceFinal.seeds (.inr z::xs)=z::TraceFinal.seeds xs := rfl
      unfold key at *
      by_cases test : j.adj.seenKey W.holes z∈seen
      · simp only [events,dispatch,List.flatMap_cons,compile,List.filterMap_cons,selected,h,
          firstOnly,if_pos test,decide_eq_false (fun h : j.adj.seenKey W.holes z∉seen => h test),ih,Bool.or_true,Bool.true_or,
          Bool.false_or,if_true,Bool.false_eq_true,if_false,List.append_nil,true_and]
        exact ⟨rfl,trivial⟩
      · simp only [events,dispatch,List.flatMap_cons,compile,List.filterMap_cons,selected,h,
          firstOnly,if_neg test,decide_eq_true test,ih,Bool.or_true,if_true,List.append_assoc,true_and]
        exact ⟨rfl,trivial⟩
#print axioms dispatch_eq

def traceKeys (j : Job T W) (a : ForwardTables) :=
  events (j.adj.seenKey W.holes) [] (TraceFinal.stages j.adj W.robot W.holes a)

theorem selected_sub (l : List Event) :
    (l.filterMap (selected false)).Sublist (l.filterMap (selected true)) := by
  induction l with
  | nil => exact .slnil
  | cons e l ih =>
    cases e with
    | note => exact ih
    | emplace z f =>
      cases f
      · exact ih.cons z
      · exact ih.cons₂ z
#print axioms selected_sub

-- Every retained key in the current scope, and the attempted node even on a
-- duplicate, have different occurrence positions in the original source order.
def held (pre : List Event) (z : Seed) :=
  ((pre.filterMap (selected false)).filter (fun x => decide (invocation x=invocation z)))++[z]

theorem emplace_space (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (pre post : List Event) (z : Seed) (fresh : Bool)
    (cut : traceKeys j a=pre++.emplace z fresh::post) (path : ProbePath) (ok : KeptPath j path) :
    (held pre z).Sublist (j.adj.seeds W.robot) ∧
    ((held pre z).map fun x => nodeCells (seedVectors j x)).sum≤seenCells j ∧
    (path z).length≤2*((j.adj.kids ((invocation z).center W.robot)).length+1) ∧
    keyEvents (seedVectors j z) (path z)≤signature T.vertices.length := by
  have all : (traceKeys j a).filterMap (selected true)=actualSeeds j a :=
    (dispatch_eq j (fun _ => []) [] _).2.1
  rw [cut,List.filterMap_append,raw_eq j u] at all
  have sub : (held pre z).Sublist (j.adj.seeds W.robot) := by
    refine List.Sublist.trans (l₂:=(j.adj.seeds W.robot).filter (probeGuard T W.robot W.holes)) ?_ List.filter_sublist
    rw [← all]
    apply List.Sublist.append (List.filter_sublist.trans (selected_sub pre))
    exact (List.nil_sublist (post.filterMap (selected true))).cons₂ z
  have m : z∈j.adj.seeds W.robot := sub.subset (by simp [held])
  exact ⟨sub,(seen_store j).2 _ sub,ok _ m,key_bound j m _ (ok _ m)⟩
#print axioms emplace_space

theorem dispatched (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (M B : Nat) :
    let body := atSeed j.adj W.robot W.holes a M B
    (traceKeys j a).flatMap (compile j body)=dispatch j.adj W.robot W.holes body []
      (TraceFinal.stages j.adj W.robot W.holes a) ∧
    (traceKeys j a).filterMap (selected false)=j.adj.kept W.holes W.robot := by
  intro body
  have h := dispatch_eq j body [] (TraceFinal.stages j.adj W.robot W.holes a)
  exact ⟨h.1,h.2.2.trans (stage_kept j u)⟩
#print axioms dispatched
end P2775Temporal.Scan.FinalIntegration
