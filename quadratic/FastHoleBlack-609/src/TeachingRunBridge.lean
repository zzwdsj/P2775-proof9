import TeachingExactRow
namespace TeachingRunBridge
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open TeachingPrice TeachingBridge TeachingExactRow
inductive RowRun : Row → List Layer → Row → Prop where
  | nil {v} : Finished (asState v) → RowRun v [] v
  | cons {v r p rs w} :
      LegalAF r (asState v) p (greedy r (asState v) p) →
      RowRun (layerAfter v r p) rs w →
      RowRun v (r::rs) w

theorem row_run_to_af {v w:Row} {rs:List Layer} (h:RowRun v rs w):
    Finished (asState w) ∧
      GreedyRun (asState v) rs (w.c-v.c-(rs.length:Int)-AFBridge.cut (asState v)):=by
  induction h with
  | @nil v fin =>
    refine ⟨fin,?_⟩
    have c:AFBridge.cut (asState v)=0:=by obtain ⟨a,l,b⟩:=fin; simp [AFBridge.cut,a,l,b]
    simpa [c] using (GreedyRun.nil fin)
  | @cons v r p rs w leg rest ih =>
    obtain ⟨fin,tail⟩:=ih
    have eq:=layer_state_exact v r p leg
    have cost:=layer_fee_exact v r p leg
    rw [eq] at tail
    have hh:=GreedyRun.cons leg tail
    refine ⟨fin,?_⟩
    have ec:(fee r p (greedy r (asState v) p):Int)+
          AFBridge.cut (AFBridge.out r (asState v) p (greedy r (asState v) p))+
          (w.c-(layerAfter v r p).c-(rs.length:Int)-
            AFBridge.cut (AFBridge.out r (asState v) p (greedy r (asState v) p)))=
        w.c-v.c-((r::rs).length:Int)-AFBridge.cut (asState v):=by
      simp only [List.length_cons,Int.natCast_succ];omega
    rw [ec] at hh
    exact hh

theorem af_to_row_run {t:State} {rs:List Layer} {f:Int} (h:GreedyRun t rs f)
    (v:Row) (eq:asState v=t):
    ∃ w,RowRun v rs w ∧ Finished (asState w) ∧
      w.c=v.c+(rs.length:Int)+AFBridge.cut t+f:=by
  induction h generalizing v with
  | @nil t fin =>
    have init:Finished (asState v):=eq.symm ▸ fin
    have c:AFBridge.cut t=0:=by obtain ⟨a,l,b⟩:=fin; simp [AFBridge.cut,a,l,b]
    exact ⟨v,.nil init,init,by simp [c]⟩
  | @cons t r p rs f leg tail ih =>
    have l:LegalAF r (asState v) p (greedy r (asState v) p):=by rwa [eq]
    have st:asState (layerAfter v r p)=AFBridge.out r t p (greedy r t p):=by
      rw [layer_state_exact v r p l,eq]
    obtain ⟨w,run,fin,c⟩:=ih (layerAfter v r p) st
    have c0:=layer_fee_exact v r p l
    rw [eq] at c0
    exact ⟨w,.cons l run,fin,by simp only [List.length_cons,Int.natCast_succ];omega⟩

theorem run_budget_equivalence (v:Row) (rs:List Layer) (B:Int):
    (∃ w,RowRun v rs w∧w.c≤B)↔
      ∃ f,GreedyRun (asState v) rs f ∧ v.c+(rs.length:Int)+AFBridge.cut (asState v)+f≤B:=by
  constructor
  · rintro ⟨w,h,le⟩
    obtain ⟨_,r⟩:=row_run_to_af h
    exact ⟨_,r,by omega⟩
  · rintro ⟨f,h,le⟩
    obtain ⟨w,run,_,c⟩:=af_to_row_run h v rfl
    exact ⟨w,run,by omega⟩

def exactSeed (t:EntryState) (p:Nat):Row:=
  let v:=initial t
  ⟨v.a+v.l-v.b,v.l,v.b,(p:Int)-AFBridge.cut v⟩

theorem exactSeed_state (t:EntryState) (p:Nat):asState (exactSeed t p)=initial t:=by
  unfold exactSeed
  generalize initial t=u
  cases u
  simp [asState]

theorem exactSeed_budget (t:EntryState) (p:Nat) (rs:List Layer) (B:Int):
    (∃ w,RowRun (exactSeed t p) rs w∧w.c≤B)↔
      ∃ f,GreedyRun (initial t) rs f∧(p:Int)+(rs.length:Int)+f≤B:=by
  rw [run_budget_equivalence,exactSeed_state]
  have c:(exactSeed t p).c=(p:Int)-AFBridge.cut (initial t):=rfl
  rw [c]
  constructor <;> rintro ⟨f,h,le⟩ <;> exact ⟨f,h,by omega⟩

#print axioms row_run_to_af
#print axioms af_to_row_run
#print axioms run_budget_equivalence
#print axioms exactSeed_state
#print axioms exactSeed_budget
end TeachingRunBridge
