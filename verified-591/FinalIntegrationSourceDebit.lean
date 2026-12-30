import FinalIntegrationExecutionParts
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def dpStart := fresh (0,0) 0

def DPEvents (j : Job T W) (core : Log) (v : Int) (out : String) :=
  let s := replayCapacity core dpStart
  let events := decorated core v out
  (events.filterMap visible=core++[.output v out]) ∧
  s.cur.size=0 ∧ s.rows.size=0 ∧
  Life s.cur.cap (arena s.cur) (micro s.cur .drop) ⟨0,0,0,0⟩ ∧
  Life s.rows.cap (arena s.rows) (micro s.rows .drop) ⟨0,0,0,0⟩ ∧
  elementSum events+( (batches j).map scalarBill).sum=releaseFee (0,0) (batches j) (trims j) ∧
  ∀ x y op e, core=x++op::y → event op=[e] →
    let p := replayCapacity x dpStart
    OwnerPoint j p e ∧
    expandA dpStart core=expandA dpStart x++(.inl op::(detail p [e]++expandA (change p e) y))

theorem dp_events {j : Job T W} {core : Log} (v : Int) (out : String)
    (h : Script 0 (tape core) (batches j) (trims j)) : DPEvents j core v out := by
  have r : replayCapacity core dpStart=(prior (batches j)).atSize 0 := by
    rw [replay_tape]; exact h.run initialCarry
  have c : (replayCapacity core dpStart).cur.size=0 := by rw [r]; rfl
  have b : (replayCapacity core dpStart).rows.size=0 := by rw [r]; rfl
  have sh := (shutdown_eq _ c b).2.2
  have e := decorated_eq core v out c b
  refine ⟨e.1,c,b,sh.1,sh.2,?_,annotated_cut h⟩
  rw [e.2]
  simpa only [Nat.mul_zero,Nat.zero_add] using (h.debit_steps initialCarry).2
#print axioms dp_events

-- Only the vector element part is obtained by summing hidden micro-operations.
-- The other terms keep their existing model allowances.
def debited (j : Job T W) (a : ForwardTables) (parent : Nat) (core : Log) (v : Int)
    (out : String) (refs : Nat → References j) :=
  let ps := bills (order j a zeroed) (fun k => bindPath j a (refs k))
  setupCharge j a parent+(ps.map (entryCharge j a)).sum+
    (elementSum (decorated core v out)+((batches j).map scalarBill).sum)+
    ((order j a zeroed).map (metered j a)).sum

def Debits (j : Job T W) (a : ForwardTables) (parent : Nat) (core : Log) (v : Int)
    (out : String) :=
  ∀ refs : Nat → References j,
    let ps := bills (order j a zeroed) (fun k => bindPath j a (refs k))
    BoundComparisons j a refs ∧ SourcePasses j ps ∧
    debited j a parent core v out refs=sourceCost j parent ps ∧
    debited j a parent core v out refs≤1441296000*(T.vertices.length*T.vertices.length)*T.vertices.length

theorem source_debit_steps (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (parent : Nat) (core : Log) (v : Int) (out : String)
    (h : Script 0 (tape core) (batches j) (trims j)) :
    DPEvents j core v out ∧ Debits j a parent core v out := by
  have dp := dp_events v out h
  refine ⟨dp,?_⟩
  intro refs ps
  let paths := fun k => bindPath j a (refs k)
  obtain ⟨obs,bs,ts,_,fee,bound,_⟩ := global_projection j u zeroed parent paths
    (fun k => bound_path j a (refs k))
  have cost : debited j a parent core v out refs=ledger j a parent (order j a zeroed) paths := by
    have eq : order j a zeroed=roundsUsed j := (driver_cut j u zeroed).2
    have t : totalCharge j a parent (order j a zeroed) paths=ledger j a parent (order j a zeroed) paths :=
      by rw [eq]; exact total_eq j u parent paths
    rw [← t,totalCharge,bs,ts,debited,dp.2.2.2.2.2.1]
  exact ⟨bound_comparisons j u refs,obs,cost.trans fee,cost.symm ▸ bound⟩
#print axioms source_debit_steps

def RunAudit (b : Board I W) (es : Log) (v : Int) (out : String) :=
  let core := (solve b zeroed).1
  let l := line I W
  let a := I.tables l W.holes
  es=core++[.output v out] ∧ (decorated core v out).filterMap visible=es ∧
  if f : W.holes W.robot=true then
    if l.all W.holes then tape core=[] ∧ elementSum (decorated core v out)=0 else
    ∃ ne : W.robot≠I.t,
      let j := b.job f ne
      core=firstLog I W++setup I l W.holes++flattenRounds (chunks j a zeroed (order j a zeroed)) ∧
      AllParts j a ∧ DPEvents j core v out ∧ Debits j a I.n core v out
  else tape core=[] ∧ elementSum (decorated core v out)=0

theorem run_audit (b : Board I W) {es : Log} {v : Int} {out : String}
    (run : Executes b zeroed es v out) : RunAudit b es v out := by
  let core := (solve b zeroed).1
  have eq : es=core++[.output v out] := run.2.1
  have same : tape es=tape core := by rw [eq,tape,strip_app]; exact List.append_nil _
  have h := whole_capacity b run
  have early (e : tape es=[]) :
      (decorated core v out).filterMap visible=es ∧ tape core=[] ∧ elementSum (decorated core v out)=0 := by
    rw [same] at e
    have z : replayCapacity core dpStart=dpStart := by rw [replay_tape,e]; rfl
    have g := decorated_eq core v out (by change (replayCapacity core dpStart).cur.size=0; rw [z]; rfl)
      (by change (replayCapacity core dpStart).rows.size=0; rw [z]; rfl)
    exact ⟨g.1.trans eq.symm,e,by rw [g.2,e]; rfl⟩
  refine ⟨eq,?_⟩
  unfold FullDP at h
  split at h
  · rename_i f
    rw [dif_pos f]
    split at h
    · rename_i free
      rw [if_pos free]; exact early h
    · rename_i bad
      rw [if_neg bad]
      obtain ⟨ne,s,_,_,_⟩ := h
      have u := I.located b.start (I.path_spec b.start) W.holes
      rw [same] at s
      obtain ⟨dp,cost⟩ := source_debit_steps _ u I.n _ v out s
      refine ⟨dp.1.trans eq.symm,ne,?_,all_parts _ u,dp,cost⟩
      obtain ⟨_,r,_⟩ := enter_job b zeroed f (Bool.eq_false_iff.mpr bad)
      rw [r,pre]
      have d := driver_cut (b.job f ne) u zeroed
      have o : order (b.job f ne) (I.tables (line I W) W.holes) zeroed=roundsUsed (b.job f ne) := d.2
      rw [o]
      exact congrArg (List.append _) d.1
  · rename_i f
    rw [dif_neg f]
    exact early h
#print axioms run_audit

end P2775Temporal.Scan.FinalIntegration
