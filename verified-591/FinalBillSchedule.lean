import FinalBillReuse
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged
variable {n K H : Nat} {rs : List Layer} {T : RootedTree} {W : World}

def produced (K H : Nat) (M : Calls) : Batch :=
  ((M.foldl (storeAdd K H) blank).keys.length,(switchRow M).length)

def schedule (n K H : Nat) (p : Trials) {rs : List Layer} (q : LoopPlan rs)
    (L : Calls) (B : Nat) : List Batch :=
  if L.isEmpty then [] else
  match q with
  | .last _ => []
  | .station (r:=r) (rs:=tail) _ _ t =>
    let M := stationCalls L B r tail
    produced K H M :: schedule n K H p t (switchRow M) B
  | .chain (cs:=cs) (rs:=tail) _ _ _ t =>
    let M := cachedCalls n L B cs tail
    let cur := switchRow M
    let C := cppPolicy n p cs tail cur B
    produced K H M :: (if C<B then schedule n K H p t (reduceCalls cur tail C) C
                        else schedule n K H p t cur B)

def Sized (n k : Nat) (l : List Batch) :=
  l.length≤k ∧ ∀ b∈l, ValidBatch n b

theorem prepend_batch {l : List Batch} {k j : Nat} {M : Calls}
    (h : Certified n K H M) (s : Sized n k l) (lt : k<j) :
    Sized n j (produced K H M::l) := by
  refine ⟨by rw [List.length_cons]; have := s.1; omega,?_⟩
  intro b m
  rcases List.mem_cons.mp m with rfl|a
  · exact ⟨h.2.1,h.2.2.1⟩
  exact s.2 _ a
#print axioms prepend_batch

theorem schedule_ok (q : LoopPlan rs) (p : Trials) (L : Calls) (B : Nat)
    (h : (audit n K H p q L B).2) :
    Sized n rs.length (schedule n K H p q L B) := by
  induction q generalizing L B with
  | last => cases L <;> simp [schedule,Sized]
  | @station r tail a bit t ih =>
    cases L with
    | nil => simp [schedule,Sized]
    | cons x xs =>
      simp only [audit,schedule,List.isEmpty_cons,Bool.false_eq_true,if_false] at h ⊢
      exact prepend_batch h.2.1 (ih _ _ h.2.2) (by simp)
  | @chain cs tail ne pl edge t ih =>
    cases L with
    | nil => simp [schedule,Sized]
    | cons x xs =>
      simp only [audit,schedule,List.isEmpty_cons,Bool.false_eq_true,if_false] at h ⊢
      have lt : tail.length<(cs++tail).length := by
        have := List.length_pos_iff.mpr ne
        rw [List.length_append]; omega
      apply prepend_batch h.2.2.1 _ lt
      split
      · rename_i a; rw [if_pos a] at h; exact ih _ _ h.2.2.2
      · rename_i a; rw [if_neg a] at h; exact ih _ _ h.2.2.2
#print axioms schedule_ok

def passBatches (j : Job T W) (p : Trials) (B : Nat) : List Batch :=
  let rs := rows T W.robot W.holes
  let L := j.adj.countedEntries W.robot W.holes B
  (0,L.length)::schedule T.vertices.length (rs.map targets).sum (rs.map holes).sum p
    (treePlan j.va j.vs j.ns) L B

theorem pass_ok (j : Job T W) (p : Trials) (B : Nat) :
    Sized T.vertices.length (T.vertices.length+1) (passBatches j p B) := by
  have a := schedule_ok _ _ _ _ (job_round j p B).1
  have h := (j.friend_memory (cppPolicy T.vertices.length p) B)
  rw [friendTrace.eq_def] at h
  have cap := (capacity_totals j.vs j.va).1
  have len := suffix_size (rows T W.robot W.holes)
  unfold passBatches
  dsimp only
  refine ⟨by rw [List.length_cons]; exact Nat.succ_le_succ (Nat.le_trans a.1 (Nat.le_trans len (Nat.le_of_lt cap))),?_⟩
  intro b m
  rcases List.mem_cons.mp m with rfl|u
  · refine ⟨Nat.zero_le _,?_⟩
    simp only [j.adj.counted_entries j.vs j.ns,j.adj.entries_eq j.vs j.ns j.va j.ha]
    exact h.1
  exact a.2 _ u
#print axioms pass_ok

def timeline (j : Job T W) : Nat → Trials → Phase → List Batch
  | 0,_,_ => []
  | fuel+1,p,s =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let r := (j.roundExec p B blank.loc).result
    let a := passBatches j p B
    if bestCost r.2<infCost ∨ r.1=infCost then a else
      a ++ timeline j fuel (updateTrials p B r.1) (nextPhase n r.1)

theorem timeline_ok (j : Job T W) (fuel : Nat) (p : Trials) (s : Phase) :
    Sized T.vertices.length ((j.play fuel p s blank.loc).bills.length*(T.vertices.length+1))
      (timeline j fuel p s) := by
  induction fuel generalizing p s with
  | zero => simp [timeline,Sized]
  | succ k ih =>
    let n := T.vertices.length
    let B := phaseBudget n s
    let e := j.roundExec p B blank.loc
    have a := pass_ok j p B
    rw [timeline,Job.play]
    dsimp only
    rw [(j.round_exec p B).2.1]
    split
    · rw [List.length_cons,List.length_nil,Nat.one_mul]
      exact a
    · have b := ih (updateTrials p B e.result.1) (nextPhase n e.result.1)
      refine ⟨?_,fun x m => (List.mem_append.mp m).elim (a.2 x) (b.2 x)⟩
      rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add b.1 a.1
#print axioms timeline_ok
end P2775Temporal.Scan.Phys
