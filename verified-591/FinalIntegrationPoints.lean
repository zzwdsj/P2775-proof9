import FinalIntegrationBuffers
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i B : Nat} {rs : List Layer} {L : Calls}

def locals (n : Nat) : Part → Nat
  | .stop => 0
  | .last r .. | .st _ _ r .. => prefixLive r.side.length
  | .co _ _ _ cs _ L => if 8≤cs.length ∧ 64≤L.length then cacheSpace n cs.length else 0

def prefixOK (a : ForwardTables) (n K H j B : Nat) (rs : List Layer) (raw : Calls) :=
  Written n K H (cppSaved B rs raw) ∧
  ∀ k, PrefixStore a K H j B rs (raw.take k)

def checked (a : ForwardTables) (n K H : Nat) : Part → Prop
  | .stop => True
  | .last r B L => ∀ x∈L, TerminalOK r x.1 x.2
  | .st i B r tail L => StationSafe r tail L ∧ Guarded a i tail (cppStation r tail L) ∧
      prefixOK a n K H i B tail (cppStation r tail L)
  | .co i B p cs tail L =>
    let j := i+cs.length-1
    let cur := outputRows i n B cs tail L
    ExitSafe i cs tail L ∧ (∀ e∈(cppBatch i n cs L).1, CacheSafe n i cs e) ∧
    Guarded a j tail (cppCorridor i n infCost cs tail L) ∧
    prefixOK a n K H j B tail (cppCorridor i n B cs tail L) ∧
    (∀ x∈cur, ScoreOK tail x ∧ ∀ c∈operands j x.1, LBCell.valid a c) ∧
    limitAt a i n p cs cur B=cppLimit i n p cs tail cur B ∧
    ∀ C, trimLive a j C [] [] cur=cppTrim tail C cur

theorem pointwise (j : Job T W) (q : LoopPlan rs) (f : CppAt T.vertices.length K H i rs L)
    (u : Located a T.vertices.length i rs) (bud : B≤infCost) (p : Trials)
    (before : List Layer) (cut : rows T W.robot W.holes=before++rs) :
    ∀ v∈pieces a T.vertices.length i p q L B,
      checked a T.vertices.length K H v ∧ LocalSpace j (locals T.vertices.length v) := by
  induction q generalizing i L B p before with
  | @last r h =>
    have safe := run_safe (LoopPlan.last h) f u bud p
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; exact ⟨trivial,.quiet⟩
    rename_i ne
    rw [RunSafe,if_neg ne] at safe
    intro v m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨safe,.station r (by rw [cut]; simp)⟩
  | @station r tail g bit t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; exact ⟨trivial,.quiet⟩
    rename_i ne
    have safe := run_safe (LoopPlan.station g bit t) f u bud p
    rw [RunSafe,if_neg ne] at safe
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1⟩,.station r (by rw [cut]; simp)⟩
    obtain ⟨eq,next⟩ := f.station g bit bud
    rw [eq] at m
    exact ih next (Located.next (cs:=[r]) (rs:=tail) u) bud p (before++[r])
      (by simp [cut]) v m
  | @chain cs tail ne pl edge t ih =>
    rw [pieces]
    split
    · intro v m; obtain rfl := List.mem_singleton.mp m; exact ⟨trivial,.quiet⟩
    rename_i more
    have safe := run_safe (LoopPlan.chain ne pl edge t) f u bud p
    rw [RunSafe,if_neg more] at safe
    obtain ⟨ex,cache,guard,w,pr,score,_⟩ := safe
    have sc := f.scores ne pl edge bud u
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨⟨ex,cache,guard,⟨w,pr⟩,score,scores_limit sc _ _ _,fun C => ?_⟩,?_⟩
      · simp only [outputRows,scores_trim sc,List.nil_append]
      · have h := LocalSpace.chain (j:=j) before cs tail (by rw [cut,List.append_assoc]) (decide (8≤cs.length ∧ 64≤L.length))
        simpa only [locals,decide_eq_true_eq] using h
    obtain ⟨eq,next,_⟩ := f.chain ne pl bud
    simp only [outputRows,scores_trim sc,List.nil_append,cpp_trim] at m
    rw [eq] at m
    have h : rows T W.robot W.holes=(before++cs)++tail := by rw [cut,List.append_assoc]
    split at m
    · rename_i lt
      exact ih (next.reduce _) u.next (Nat.le_trans (Nat.le_of_lt lt) bud) _ _ h v m
    · exact ih next u.next bud p _ h v m
#print axioms pointwise

theorem actual_prefix {j : Job T W} {raw : Calls} {l r : List Phys.Batch}
    (p : prefixOK a n K H i B rs raw)
    (eq : batches j=l++produced K H (cppSaved B rs raw)::r) (k : Nat) :
    let xs := cppSaved B rs (raw.take k)
    let st := xs.foldl (storeAdd K H) blank
    let c := (Phys.travel (0,0) l).1
    let q := saves a (some (0,0)) K H i B (raw.take k) (some (liveStart (some (0,0)) blank.loc))
    (∃ buf, q.2=some ⟨st.keys,st.loc,buf⟩ ∧ ∀ t, Defined (buf t).v) ∧
    (∀ cur, replayCapacity q.1 ⟨cur,⟨0,c.1,0⟩⟩=⟨cur,(Vec.mk 0 c.1 0).batch st.keys.length⟩) ∧
    Storage j (doubleSpace c (produced K H (cppSaved B rs raw))
      (st.keys.length-1) st.keys.length 0 0) := by
  intro xs st c q
  obtain ⟨buf,e,wr,_⟩ := prefix_state ((p.2 k).1 (some (0,0)))
  have cap : st.keys.length≤(produced K H (cppSaved B rs raw)).1 := by
    unfold produced
    rw [← List.take_append_drop k raw]
    simp only [cppSaved,List.filter_append,List.map_append,List.foldl_append]
    exact keys_grow _ _ st _
  exact ⟨⟨buf,e,initialized wr⟩,fun cur => saves_cap _ e cur ⟨0,c.1,0⟩,
    .during l r _ eq (st.keys.length-1) _ _ _ (Nat.le_trans (Nat.sub_le _ _) cap) cap (Nat.zero_le _) (Nat.zero_le _)⟩
#print axioms actual_prefix
end P2775Temporal.Scan.FinalIntegration
