import FinalIntegrationStreams
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem first_neutral (cs : List Layer) (i : Nat) (c : TraceFinal.Caps) :
    replayCapacity (firstOps i cs) c=c ∧
    replayCapacity (cs.map fun r => Op.read "h[line]" r.idx r.realHole.toNat) c=c := by
  induction cs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    refine ⟨?_,(ih i).2⟩
    rw [firstOps,capacity_append]
    split
    · rfl
    · exact (ih (i+1)).1
#print axioms first_neutral

theorem chain_buffer {n K H i B : Nat} {cs rs : List Layer} {L : Calls}
    (f : CppAt n K H i (cs++rs) L) (u : Located a n i (cs++rs)) (ne : cs≠[])
    (pl : ∀ r∈cs, Plain r) (bud : B≤infCost) (init : Option Label) (c : Phys.Caps) :
    let b := produced K H (cppSaved B rs (cppCorridor i n B cs rs L))
    replayCapacity (chain a init K H i n B cs blank.loc L).1 (fresh c L.length)=
      ⟨(buffers c b).2,{(buffers c b).1 with size := 0}⟩ := by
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
  have goal := stream_flush (modes_cap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (xs:=xs) he good c
  have neutral (s : TraceFinal.Caps) :
      replayCapacity ((if 8≤cs.length then [Op.test "cur.size>=64" on] else []) ++
        (if on then [.vector "cache" (.make (3*(cs.length+1)*(2*n+1)))] else [])) s=s := by
    split <;> split <;> rfl
  unfold chain
  dsimp only
  have t (s : TraceFinal.Caps) : replayCapacity (if 8≤cs.length then [Op.test "cur.size>=64" on] else []) s=s := by split <;> rfl
  have v (s : TraceFinal.Caps) : replayCapacity (if on then [Op.vector "cache" (.make (3*(cs.length+1)*(2*n+1)))] else []) s=s := by split <;> rfl
  unfold on at t v
  simp only [capacity_append,(first_neutral cs i _).1,(first_neutral cs i _).2,t,v]
  exact goal
#print axioms chain_buffer
end P2775Temporal.Scan.FinalIntegration
