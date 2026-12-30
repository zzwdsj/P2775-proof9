import FinalIntegrationDrainTape
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem prefix_tape (l : List Nat) : strip event (prefixOps "p" l)=[] := by
  unfold prefixOps
  sweep_tape
#print axioms prefix_tape
theorem station_events {n K H i B : Nat} {r : Layer} {rs : List Layer} {L : Calls}
    (f : CppAt n K H i (r::rs) L) (u : Located a n i (r::rs)) (st : Station r)
    (bit : r.canStop≤1) (bud : B≤infCost) (init : Option Label) :
    let b := produced K H (cppSaved B rs (cppStation r rs L))
    strip event (station a init K H i B r blank.loc L).1=flushing L.length b := by
  intro b
  have h := (station_val a init K H i B r blank.loc L).trans (f.station_live st bit bud u init)
  simp only [station,pre] at h ⊢
  rw [strip_app,prefix_tape,List.nil_append]
  have loc : Located a n (i+1) rs := Located.next (cs:=[r]) (rs:=rs) u
  have hist := f.station_history u st bit init B (cppStation r rs L).length
  rw [List.take_length] at hist
  obtain ⟨w,e,_⟩ := hist
  exact flush_tape (interpret_rows _ _ _ _ _ _ _ _ (station_clean ..))
    (buf:=w) (by rw [interpret_val,station_raw,loc.station]; exact e) h
#print axioms station_events

theorem chain_events {n K H i B : Nat} {cs rs : List Layer} {L : Calls}
    (f : CppAt n K H i (cs++rs) L) (u : Located a n i (cs++rs)) (ne : cs≠[])
    (pl : ∀ r∈cs, Plain r) (bud : B≤infCost) (init : Option Label) :
    let b := produced K H (cppSaved B rs (cppCorridor i n B cs rs L))
    strip event (chain a init K H i n B cs blank.loc L).1=flushing L.length b := by
  intro b
  let j := i+cs.length-1
  have loc : Located a n (j+1) rs := by
    have := f.pos
    rw [show j+1=i+cs.length by unfold j; omega]
    exact u.next
  have ok : ∀ e∈(cppBatch i n cs L).1, ∀ x∈cppY i infCost cs rs e,
      atGuard a j B x=cppGuard B rs x := by
    intro e m x h
    exact loc.guard B x (f.columns (f.chain_tested ne pl x (List.mem_flatMap.mpr ⟨e,m,h⟩)).2)
  let on := decide (8≤cs.length ∧ 64≤L.length)
  let q := modes a init K H i n j B (a.count targets (j+1)) (a.count holes (j+1))
    on cs (fun _ => -1) (cppQueries i cs L) (some (liveStart init blank.loc))
  let raw := cppCorridor i n B cs rs L
  let xs := cppSaved B rs raw
  let st := xs.foldl (storeAdd K H) blank
  have hist := f.chain_history u ne pl init B (cppCorridor i n B cs rs L).length
  rw [List.take_length] at hist
  obtain ⟨w,e,_⟩ := hist
  have he : q.2=some ⟨st.keys,st.loc,w⟩ := by
    unfold q
    rw [modes_val,loc.counts,loc.counts,stream_modes init K H i n B on cs rs (fun _ => -1)
      (cppQueries i cs L) _ ok]

    have eq : raw.foldl (pushChecked init K H (atGuard a j B)) (some (liveStart init blank.loc))=
        raw.foldl (pushChecked init K H (cppGuard B rs)) (some (liveStart init blank.loc)) := by
      apply push_congr
      intro x hx
      obtain ⟨ev,m,mx⟩ := List.mem_flatMap.mp hx
      apply ok ev m
      rw [← y_at] at mx
      rw [← y_all]
      exact (List.takeWhile_sublist _).subset mx
    exact eq.symm.trans e
  have good : (bindRun q (advance K H L.length)).2=some (switchRow xs,blank.loc) :=
    (chain_val a init K H i n B cs blank.loc L).trans (f.chain_live ne pl bud u init)
  have goal := flush_tape (modes_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (xs:=xs) he good
  have hd (rs : List Layer) (k : Nat) : strip event (firstOps k rs)=[] ∧
      strip event (rs.map fun r => Op.read "h[line]" r.idx r.realHole.toNat)=[] := by
    induction rs generalizing k with
    | nil => exact ⟨rfl,rfl⟩
    | cons r rs ih =>
      refine ⟨?_,(ih k).2⟩
      rw [firstOps,strip_app]
      split
      · rfl
      · rw [(ih (k+1)).1]; rfl
  simp only [chain,strip_app,(hd cs i).1,(hd cs i).2]
  sweep_tape
  exact goal
#print axioms chain_events

theorem terminal_tape (r : Layer) (B ans : Nat) (l : Calls) :
    strip event (terminal r B ans l).1=[] := by
  induction l generalizing ans with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨t,v⟩
    rw [terminal]
    simp only [strip_app]
    have e : strip event (terminalOne r B ans t v).1=[] := by
      unfold terminalOne
      dsimp only
      all_goals repeat' first | rfl | split
    rw [e,ih]; rfl
#print axioms terminal_tape

theorem condition_tape (l : List (String × Bool)) : strip event (condition l)=[] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [condition,strip_cons,strip_ite,ih]; sweep_tape
#print axioms condition_tape

theorem scores_tape (j : Nat) (C : Option Nat) (xs : Calls) (i c : Nat) :
    strip event (scanScores a j C xs i c)=[] := by
  induction xs generalizing i c with
  | nil => rfl
  | cons x xs ih =>
    cases C <;> simp only [scanScores,strip_ite,strip_app,ih] <;> sweep_tape
#print axioms scores_tape

theorem limit_tape (i n : Nat) (p : Trials) (cs : List Layer) (cur : Calls) (B : Nat) :
    strip event (limitOps a i n p cs cur B)=[] := by
  simp only [limitOps,strip_app,strip_ite,condition_tape,scores_tape]
  sweep_tape
#print axioms limit_tape
end P2775Temporal.Scan.FinalIntegration
