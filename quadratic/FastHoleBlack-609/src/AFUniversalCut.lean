import AFUniversalOptimal
namespace AFUniversalCut
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open AFUniversalCap AFUniversalKeys AFUniversalOptimal
open OptimalStrictChoice TeachingChoiceTrace TeachingOptFilter TeachingExactRow

def pairs (rs : List (Layer×Pick×Int)) := rs.map fun (r,p,_) => (r,p)
def layers (rs : List (Layer×Pick×Int)) := rs.map fun (r,_,_) => r

theorem strict_raw {s v rs f u g w}
    (a:ActualTrace s rs f u) (b:StrictChoice v (pairs rs) g w) (eq:s.l=v.l) :
    BlackCap.Run (BlackCapBridge.state s) (choices rs) (BlackCapBridge.state u) := by
  induction a generalizing v g w with
  | nil s => exact .nil _
  | @cons s r p x rs c t legal rest ih =>
    simp only [pairs,List.map_cons] at b
    cases b with
    | cons gl strict tail =>
      have le:p.stop=1→2≤s.l:=by rw [eq];exact strict
      have en:(AFBridge.out r s p x).l=(AFBridge.out r v p (greedy r v p)).l:=by simp [AFBridge.out,eq]
      have good:BlackCap.Legal (BlackCapBridge.state s) (choice r p x):=by
        exact ⟨(choice_legal legal).1,(choice_legal legal).2.1,(choice_legal legal).2.2.1,(choice_legal legal).2.2.2.1,(choice_legal legal).2.2.2.2.1,(choice_legal legal).2.2.2.2.2.1,(choice_legal legal).2.2.2.2.2.2.1,(choice_legal legal).2.2.2.2.2.2.2,fun h=>le (by simpa [choice] using h)⟩
      apply BlackCap.Run.cons good
      rw [choice_next legal]
      exact ih tail en

theorem append_actual {s u t ps qs c f}
    (a:ActualTrace s ps c u) (b:ActualTrace u qs f t):
    ActualTrace s (ps++qs) (c+f) t := by
  induction a with
  | nil s=>simpa using b
  | @cons s r p x rs c u legal rest ih=>
    have h:=ActualTrace.cons legal (ih b)
    simpa [Int.add_assoc] using h

theorem actual_budget {s u rs c} (a:ActualTrace s rs c u):
    AFHoleCap.net u≤AFHoleCap.net s+AFHoleCap.budget (layers rs) ∧ s.b-AFHoleCap.budget (layers rs)≤u.b:=by
  induction a with
  | nil s=>simp [layers,AFHoleCap.budget]
  | cons legal rest ih=>
    have n:=AFHoleCap.net_out legal
    have d:=AFHoleCap.debt_out legal
    simp only [layers,List.map_cons,AFHoleCap.budget] at *
    omega

theorem actual_run {s rs f t} (a:ActualTrace s rs f t) (fin:Finished t):
    AFBridge.Run s (layers rs) f:=by
  induction a with
  | nil s=>exact .nil fin
  | cons legal rest ih=>exact .cons legal (ih fin)

theorem layers_pairs (rs:List (Layer×Pick×Int)): (pairs rs).map Prod.fst=layers rs:=by
  simp [pairs,layers,List.map_map,Function.comp_def]

theorem strict_all {s v rs f u g w}
    (a:ActualTrace s rs f u) (b:StrictChoice v (pairs rs) g w) (eq:s.l=v.l) :
    BlackCap.Run (BlackCapBridge.state s) (choices rs) (BlackCapBridge.state u) := by
  exact strict_raw a b eq

#print axioms strict_raw
#print axioms append_actual
#print axioms actual_budget
#print axioms actual_run
#print axioms strict_all
end AFUniversalCut

