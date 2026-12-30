import ActualMatching
import Discrepancy
namespace P2775Critical
open P2775Staged

def asWorld (w : P2775Discrepancy.World) : World := ⟨w.robot,w.holes⟩

-- Both previous checked developments use the identical endpoint-exchange
-- semantics. Convert the suffix proof into the staged matching plan.
theorem suffix_to_plan
    {inside : Nat→Prop} {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}
    (endpoints : ∀ r u v, avoid r u v → u≠r ∧ v≠r)
    {k s t} (h : P2775Discrepancy.Suffix inside d avoid adj k s t) :
    Plan d avoid adj k (asWorld s) (asWorld t) := by
  induction h with
  | nil w => exact Plan.nil _
  | @obstacle r a u v o w hout hlegal htail ih =>
    rcases hlegal with ⟨hne,hpath,hu,hv⟩
    have h := endpoints r u v hpath
    exact Plan.exchange (e:=(u,v)) hne h.1 h.2 hu hv hpath ih
  | @robot r v a o w hout hvout hedge h1 h2 htail ih =>
    exact Plan.robot hedge h1 h2 ih

-- Glue the critical replacement to a suffix staying outside the
-- discarded region. The replacement either restores the exact old
-- board, or changes the location of one hole from B to an equal-depth z.
-- The latter discrepancy is absorbed by the earlier Lean-checked
-- credit simulation. Final obstacle placement need not match.
theorem attach_critical_suffix
    {inside : Nat→Prop} {dep : Nat→Nat}
    {d : Nat→Nat→Nat} {avoid : Nat→Nat→Nat→Prop} {adj : Nat→Nat→Prop}
    (endpoints : ∀ r u v, avoid r u v → u≠r ∧ v≠r)
    (metrics : ∀ r, ¬inside r → P2775Discrepancy.RegionMetric inside dep d (avoid r))
    {start : World} {q0 B z : Nat} {b : Holes} {budget suffixCost : Nat}
    {goal : P2775Discrepancy.World}
    (hB : inside B) (hz : inside z) (hdepth : dep B=dep z)
    (replacement :
      (∃ k, Plan d avoid adj k start ⟨q0,b⟩ ∧ k≤budget) ∨
      (∃ k, Plan d avoid adj k start ⟨q0,shift b (B,z)⟩ ∧
        k≤budget ∧ b B=true ∧ b z=false))
    (suffix : P2775Discrepancy.Suffix inside d avoid adj suffixCost ⟨q0,b⟩ goal) :
    ∃ final k, Plan d avoid adj k start final ∧
      k≤budget+suffixCost ∧ final.robot=goal.robot := by
  rcases replacement with ⟨k,hk,hbound⟩|⟨k,hk,hbound,h1,h2⟩
  · have ss := suffix_to_plan endpoints suffix
    exact ⟨asWorld goal,k+suffixCost,hk.append ss,by omega,rfl⟩
  · have hne : B≠z := by
      intro eq
      rw [eq,h2] at h1
      contradiction
    rcases P2775Discrepancy.equal_depth_suffix inside dep d avoid adj metrics suffix hB hz hne h1 h2 hdepth with
      ⟨w,cost,hp,hcost,hrobot⟩
    have ss := suffix_to_plan endpoints hp
    exact ⟨asWorld w,k+cost,hk.append ss,by omega,hrobot⟩

#print axioms attach_critical_suffix
end P2775Critical
