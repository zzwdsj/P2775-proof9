import AFProbe
import AFGridRun

namespace AFHoleCap
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge

def net (s : State) := s.a+s.l-s.b
def supply (r : Layer) : Int := (r.realHole.toNat : Int)+r.side.length
def budget : List Layer→Int
  | [] => 0
  | r::rs => supply r+budget rs

theorem budget_nonneg (rs : List Layer) : 0≤budget rs := by
  induction rs with
  | nil => simp [budget]
  | cons r rs ih => simp [budget,supply]; omega

theorem budget_append (rs ss : List Layer) : budget (rs++ss)=budget rs+budget ss := by
  induction rs with
  | nil => simp [budget]
  | cons r rs ih => simp [budget,ih]; omega

theorem net_out {r s p x} (g : LegalAF r s p x) :
    net (out r s p x)≤net s+supply r := by
  have hy := g.release
  have hm := g.capacity
  have bx := balance_split (balance r s p x)
  unfold net supply
  simp only [P2775Temporal.AFBridge.out]
  by_cases hz : p.stop=1 <;> simp [hz,balance] at * <;> omega

theorem debt_out {r s p x} (g : LegalAF r s p x) :
    s.b-supply r≤(out r s p x).b := by
  have hx := g.use
  have hm := g.capacity
  simp only [supply,P2775Temporal.AFBridge.out,balance]
  omega

-- Unlike the black-count parameter bound, this trace has no
-- extra condition on minimal lock inventory at a parking.
inductive Raw : State → List Layer → State → Prop
  | nil (s : State) : Raw s [] s
  | cons {s r p rs t} (g : LegalAF r s p (greedy r s p))
      (tail : Raw (out r s p (greedy r s p)) rs t) : Raw s (r::rs) t

theorem raw_of_greedy {s rs c} (g : GreedyRun s rs c) :
    ∃ t, Raw s rs t ∧ Finished t := by
  induction g with
  | nil h => exact ⟨_,.nil _,h⟩
  | cons g tail ih =>
    obtain ⟨t,h,fin⟩ := ih
    exact ⟨t,.cons g h,fin⟩

theorem raw_budget {s t rs} (h : Raw s rs t) :
    net t≤net s+budget rs ∧ s.b-budget rs≤t.b := by
  induction h with
  | nil s => simp [budget]
  | cons g tail ih =>
    have n := net_out g
    have d := debt_out g
    simp only [budget]
    omega

theorem hole_cap {s u t rs ss} (pre : Raw s rs u)
    (post : Raw u ss t) (ht : Finished t)
    (rear front : Int) (hRear : net s≤rear+3)
    (hFront : budget rs+budget ss≤front) :
    u.a+u.l≤rear+front+3 ∧ u.b≤front := by
  obtain ⟨np,dp⟩ := raw_budget pre
  obtain ⟨nq,dq⟩ := raw_budget post
  have bpre := budget_nonneg rs
  have bpost := budget_nonneg ss
  unfold net at np nq hRear
  obtain ⟨_,_,hb⟩ := ht
  omega

theorem leaf_hole_cap {s u t rs ss} (pre : Raw s rs u)
    (post : Raw u ss t) (ht : Finished t) (front : Int)
    (hRear : net s≤1) (hFront : budget rs+budget ss≤front) :
    u.a+u.l≤front+1 ∧ u.b≤front := by
  obtain ⟨np,dp⟩ := raw_budget pre
  obtain ⟨nq,dq⟩ := raw_budget post
  have bpre := budget_nonneg rs
  have bpost := budget_nonneg ss
  unfold net at np nq hRear
  obtain ⟨_,_,hb⟩ := ht
  omega

-- The prior exact E-grid counts the robot as a synthetic rear point;
-- with A(s)=true, true rear holes are rearPoints.length-1.
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
theorem real_entry_bound {T : RootedTree} {s : Nat} {A : Holes}
    (G : Scan.Adj T) (a l b : Nat) (c : Int)
    (h : Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A) :
    a+l≤(rearPoints T s A).length+2 ∧ b≤2 := by
  unfold entranceLabels at h
  have q := (read_label_exact _ _ _ _ _ _ _ _).mp h
  unfold entryN at q
  omega

theorem net_real_entry {T : RootedTree} {s : Nat} {A : Holes}
    (G : Scan.Adj T) (a l b : Nat) (c : Int)
    (h : Label.mk ⟨a,l,b⟩ c∈entranceLabels G s A)
    (hRear : 1≤(rearPoints T s A).length) :
    net ⟨a,l,b⟩≤(((rearPoints T s A).length-1 : Nat):Int)+3 := by
  have q := real_entry_bound G a l b c h
  simp only [net]
  omega

#print axioms net_out
#print axioms debt_out
#print axioms raw_of_greedy
#print axioms raw_budget
#print axioms hole_cap
#print axioms leaf_hole_cap
#print axioms real_entry_bound
#print axioms net_real_entry
end AFHoleCap

