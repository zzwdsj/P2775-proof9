import TeachingOptFilter
import AFPhysicalHoleCap
namespace OptimalStrictChoice
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open TeachingChoiceTrace TeachingBridge TeachingExactRow TeachingRunBridge TeachingOptFilter
open TeachingPrice

-- Carries precisely the chosen pair list, the actual *original* AF
-- costs, and each real incoming locked-inventory condition.
inductive StrictChoice : State → List (Layer×Pick) → Int → State → Prop
  | nil (s:State) : StrictChoice s [] 0 s
  | cons {s r p rs c t}
      (g : LegalAF r s p (greedy r s p))
      (strict : p.stop=1 → 2≤s.l)
      (tail : StrictChoice (AFBridge.out r s p (greedy r s p)) rs c t) :
    StrictChoice s ((r,p)::rs)
      ((fee r p (greedy r s p):Int)+AFBridge.cut (AFBridge.out r s p (greedy r s p))+c) t

theorem from_high {s rs c} (g : ChoiceGreedy s rs c)
    (v : Row) (eq : asState v=s) (high : HighStops v rs) :
    ∃ t, StrictChoice s rs c t ∧ Finished t := by
  induction g generalizing v with
  | nil fin => exact ⟨_,.nil _,fin⟩
  | @cons s r p rs c legal tail ih =>
    rw [HighStops] at high
    have ge : LegalAF r (asState v) p (greedy r (asState v) p) := by rw [eq]; exact legal
    have next := layer_state_exact v r p ge
    rw [eq] at next
    obtain ⟨t,pr,fin⟩ := ih (layerAfter v r p) next high.2
    have strict : p.stop=1→2≤s.l := by
      intro hp
      have h := high.1 hp
      have e := congrArg State.l eq
      change v.l=s.l at e
      omega
    exact ⟨t,.cons legal strict pr,fin⟩

theorem forget {s rs c t} (g : StrictChoice s rs c t) (fin : Finished t) :
    ChoiceGreedy s rs c := by
  induction g with
  | nil s => exact .nil fin
  | cons legal strict tail ih => exact .cons legal (ih fin)

theorem trace {s rs c t} (g : StrictChoice s rs c t) :
    ∃ cs, BlackCapBridge.Trace s (rs.map Prod.fst) cs t := by
  induction g with
  | nil s => exact ⟨[],.nil _⟩
  | cons legal strict tail ih =>
    obtain ⟨cs,h⟩ := ih
    exact ⟨_,.cons legal strict h⟩

theorem split {s t pre post c} (g : StrictChoice s (pre++post) c t) :
    ∃ u cp cq, StrictChoice s pre cp u ∧ StrictChoice u post cq t ∧ cp+cq=c := by
  induction pre generalizing s c with
  | nil => exact ⟨s,0,c,.nil _,g,by omega⟩
  | cons x pre ih =>
    cases g with
    | cons legal strict tail =>
      obtain ⟨u,cp,cq,p,q,fee⟩ := ih tail
      exact ⟨u,_,cq,.cons legal strict p,q,by omega⟩

theorem trace_split {s rs ss cs t} (g : BlackCapBridge.Trace s (rs++ss) cs t) :
    ∃ u ps qs, cs=ps++qs ∧ BlackCapBridge.Trace s rs ps u ∧ BlackCapBridge.Trace u ss qs t := by
  induction rs generalizing s cs with
  | nil => exact ⟨s,[],cs,rfl,.nil _,g⟩
  | cons r rs ih =>
    cases g with
    | cons legal strict tail =>
      obtain ⟨u,ps,qs,eq,p,q⟩ := ih tail
      exact ⟨u,_,qs,by simp [eq],.cons legal strict p,q⟩

#print axioms from_high
#print axioms forget
#print axioms trace
#print axioms split
#print axioms trace_split
end OptimalStrictChoice

