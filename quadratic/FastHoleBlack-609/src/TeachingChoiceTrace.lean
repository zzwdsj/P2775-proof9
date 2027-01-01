import TeachingPhysicalRow
namespace TeachingChoiceTrace
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open TeachingPrice TeachingBridge TeachingExactRow TeachingPhysicalRow

-- The choice list carries real row data, parking, source selection
-- count, and initial side-count. Greedy normalization changes only x.
inductive ChoiceRun : State→List (Layer×Pick)→Int→Prop where
  | nil {t}:Finished t→ChoiceRun t [] 0
  | cons {t r p x rs n}:LegalAF r t p x→ChoiceRun (AFBridge.out r t p x) rs n→
      ChoiceRun t ((r,p)::rs) ((fee r p x:Int)+AFBridge.cut (AFBridge.out r t p x)+n)

inductive ChoiceGreedy : State→List (Layer×Pick)→Int→Prop where
  | nil {t}:Finished t→ChoiceGreedy t [] 0
  | cons {t r p rs n}:LegalAF r t p (greedy r t p)→
      ChoiceGreedy (AFBridge.out r t p (greedy r t p)) rs n→
      ChoiceGreedy t ((r,p)::rs)
        ((fee r p (greedy r t p):Int)+AFBridge.cut (AFBridge.out r t p (greedy r t p))+n)

theorem choice_greedy_complete {u v:State} {rs:List (Layer×Pick)} {n:Int}
    (g:ChoiceRun v rs n) (hu:Valid u) (d:Dom u v):
    ∃ k≤n, ChoiceGreedy u rs k:=by
  induction g generalizing u with
  | nil h=>
    obtain ⟨ha,hl,hb⟩:=hu
    obtain ⟨va,vl,vb⟩:=h
    obtain ⟨db,dl,dn⟩:=d
    have fin:Finished u:=by unfold Finished;unfold AFBridge.net at dn;omega
    exact ⟨0,by omega,.nil fin⟩
  | @cons v r p x rs n legal tail ih =>
    have copy:=legal_copy legal hu
    have glegal:=greedy_legal copy
    have gd:=dom_trans (greedy_dom copy) (dom_copy legal hu d)
    have cc:=dom_cut (dom_copy legal hu d)
    have ff:=fee_mono (r:=r) (p:=p) (x:=min u.a x) (y:=x) (by simp only [Int.min_def];split <;> omega)
    have cg:=greedy_step_cost copy
    obtain ⟨k,hk,run⟩:=ih (out_valid glegal) gd
    exact ⟨_,by omega,.cons glegal run⟩

theorem chosen_greedy_forget {t:State} {rs:List (Layer×Pick)} {n:Int} (g:ChoiceGreedy t rs n):
    GreedyRun t (rs.map Prod.fst) n:=by
  induction g with
  | nil h => exact .nil h
  | cons l _ ih => exact .cons l ih

theorem choice_norm_dom (t:State):Dom t t:=⟨by omega,by omega,rfl⟩

#print axioms choice_greedy_complete
#print axioms chosen_greedy_forget
end TeachingChoiceTrace
