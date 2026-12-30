import CostFinalBlocks
namespace P2775Temporal.Scan.Phys
open P2775Tree P2775Concrete P2775Trace P2775Staged P2775Actual P2775Global P2775Local
variable {T : RootedTree} {W : World}

variable {n K H : Nat} {rs : List Layer}

-- One trim count per produced batch. Terminal clear retires whatever
-- survived its producer's suffix trim, already charged by batchFee.
def forward (n : Nat) (p : Trials) {rs : List Layer} (q : LoopPlan rs)
    (L : Calls) (B : Nat) : Nat × List Nat :=
  if L.isEmpty then (0,[]) else
  match q with
  | .last (r:=r) _ => (prefixFee r.side.length+2*L.length+4,[])
  | .station (r:=r) (rs:=tail) _ _ t =>
    let cur := switchRow (stationCalls L B r tail)
    let a := forward n p t cur B
    (stationFee L B r tail+a.1,0::a.2)
  | .chain (cs:=cs) (rs:=tail) _ _ _ t =>
    let cur := switchRow (cachedCalls n L B cs tail)
    let C := cppPolicy n p cs tail cur B
    let next := if C<B then reduceCalls cur tail C else cur
    let a := if C<B then forward n p t next C else forward n p t next B
    (corridorFee n L B cs tail+a.1,(cur.length-next.length)::a.2)

theorem forward_bound (q : LoopPlan rs) (p : Trials) (L : Calls) (B : Nat)
    (cap : L.length≤36*(n*n)) (ok : (audit n K H p q L B).2) :
    (forward n p q L B).1≤8*(audit n K H p q L B).1 ∧
    (forward n p q L B).2.length=(schedule n K H p q L B).length := by
  induction q generalizing L B with
  | @last r a =>
    cases L with
    | nil => simp [forward,audit,schedule]
    | cons x xs => exact ⟨terminal_fee n _ r cap,rfl⟩
  | @station r tail a bit t ih =>
    cases L with
    | nil => simp [forward,audit,schedule]
    | cons x xs =>
      simp only [audit,forward,schedule,List.isEmpty_cons,Bool.false_eq_true,if_false,
        List.length_cons] at ok ⊢
      obtain ⟨b,e⟩ := ih _ _ ok.2.1.2.2.1 ok.2.2
      have := station_fee n (x::xs) B r tail bit
      exact ⟨by omega,congrArg Nat.succ e⟩
  | @chain cs tail ne pl edge t ih =>
    cases L with
    | nil => simp [forward,audit,schedule]
    | cons x xs =>
      simp only [audit,forward,schedule,List.isEmpty_cons,Bool.false_eq_true,if_false,
        List.length_cons] at ok ⊢
      have cf := ok.2.2.1
      have := corridor_fee n K H (x::xs) B cs tail cf
      have sub := ok.2.2.2
      split
      · rename_i h
        rw [if_pos h] at sub
        obtain ⟨b,e⟩ := ih (reduceCalls _ tail _) _ (Nat.le_trans List.filter_sublist.length_le cf.2.2.1) sub
        exact ⟨by omega,congrArg Nat.succ e⟩
      · rename_i h
        rw [if_neg h] at sub
        obtain ⟨b,e⟩ := ih _ _ cf.2.2.1 sub
        exact ⟨by omega,congrArg Nat.succ e⟩
#print axioms forward_bound

abbrev StageData := Trials × Nat
def passForward (j : Job T W) (a : StageData) :=
  forward T.vertices.length a.1 (treePlan j.va j.vs j.ns)
    (j.adj.countedEntries W.robot W.holes a.2) a.2

theorem forward_pass (j : Job T W) (a : StageData) :
    (passForward j a).1≤8*(roundUnits j a.1 a.2).1 ∧
    (0::(passForward j a).2).length=(passBatches j a.1 a.2).length := by
  have cap := (pass_ok j a.1 a.2).2 _ (List.Mem.head _)
  have h := forward_bound _ _ _ _ cap.2 (job_round j a.1 a.2).1
  exact ⟨h.1,congrArg Nat.succ h.2⟩
#print axioms forward_pass
end P2775Temporal.Scan.Phys
