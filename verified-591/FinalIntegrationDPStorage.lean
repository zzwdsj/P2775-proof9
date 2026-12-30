import FinalIntegrationCuts
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def liveDP (s : TraceFinal.Caps) := 22*s.rows.cap+5*s.cur.cap

-- Reserve on an empty cur and vector growth keep the old allocation live.
def extra (v : Vec) (op : VecOp) : Nat :=
  if v.cap < (applyVec v op).cap then (applyVec v op).cap else 0

def migrating (s : TraceFinal.Caps) : Change → Nat
  | .row op => liveDP s+22*extra s.rows op
  | .cur op => liveDP s+5*extra s.cur op

def proper (v : Vec) : VecOp → Prop
  | .push i => i=v.size
  | .clear n => n=v.size
  | .resize n => n≤v.size
  | .reserveIf _ => v.size=0
  | _ => False

def validChange (s : TraceFinal.Caps) (e : Change) :=
  s.cur.size≤s.cur.cap ∧ s.rows.size≤s.rows.cap ∧
    match e with
    | .row op => proper s.rows op
    | .cur op => proper s.cur op

theorem prior_travel (l : List Phys.Batch) : (prior l).cap=(Phys.travel (0,0) l).1 :=
  carry_travel _ initialCarry
#print axioms prior_travel

theorem size_batched (c m i : Nat) :
    ((Vec.mk 0 c m).batch i).size=i ∧ i≤((Vec.mk 0 c m).batch i).cap := by
  have h := grow ⟨0,c,m⟩ i (Nat.zero_le _)
  have e : ((Vec.mk 0 c m).batch i).size=i := by simpa using h.1
  exact ⟨e,by have z := h.2.1; rw [e] at z; exact z⟩
#print axioms size_batched

theorem moment_valid {c : Carry} {b : Phys.Batch} {s : TraceFinal.Caps} {e : Change}
    (h : Moment c b s e) : validChange s e := by
  cases h <;> simp only [validChange,loading,sending,Carry.atSize,proper,
    (size_batched ..).1] <;> repeat' first | assumption | exact (size_batched ..).2 | exact Nat.zero_le _ | exact fits_after _ _ | constructor
#print axioms moment_valid

theorem moved_cap (c m i : Nat) :
    ((Vec.mk 0 c m).batch i).cap=((Vec.mk 0 c 0).batch i).cap := by
  rw [cumulative c m i]
#print axioms moved_cap

theorem doubled (s : TraceFinal.Caps) (e : Change) :
    migrating s e≤liveDP s+liveDP (change s e) := by
  cases e <;> simp only [migrating,extra,liveDP,change] <;> split <;> omega
#print axioms doubled

theorem point_storage {j : Job T W} {s : TraceFinal.Caps} {e : Change} (h : Point j s e) :
    validChange s e ∧ ∃ w, Storage j w ∧ migrating s e≤w := by
  cases h with
  | last l r old eq le =>
    refine ⟨⟨le,Nat.zero_le _,rfl⟩,_,.boundary l r eq,?_⟩
    simp only [migrating,liveDP,Carry.atSize,extra,applyVec,prior_travel,Nat.lt_irrefl,if_false,
      Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | during l r b eq m =>
    refine ⟨moment_valid m,?_⟩
    have d := doubled s e
    have z : 0≤b.2 := Nat.zero_le _
    have y := Nat.le_refl b.1
    have t := Nat.le_refl b.2
    have cov := Storage.during l r b eq
    cases m
    case' load old i bound hi => refine ⟨_,cov i (i+1) 0 0 (Nat.le_of_lt hi) hi z z,Nat.le_trans d ?_⟩
    case' reset old bound => refine ⟨_,cov _ _ 0 0 y y z z,Nat.le_trans d ?_⟩
    case' reserve => refine ⟨_,cov _ _ 0 0 y y z z,Nat.le_trans d ?_⟩
    case' send k hk => refine ⟨_,cov _ _ k (k+1) y y (Nat.le_of_lt hk) hk,Nat.le_trans d ?_⟩
    case' empty => refine ⟨_,cov _ _ _ _ y y t t,Nat.le_trans d ?_⟩
    case' trim k hk => refine ⟨_,cov _ _ _ _ y y t t,Nat.le_trans d ?_⟩
    all_goals
      simp only [liveDP,loading,sending,Carry.atSize,change,applyVec,carryStep,retained,buffers,
        doubleSpace,prior_travel,← Vec.batch.eq_2, moved_cap,Vec.batch.eq_1,Nat.succ_eq_add_one]
      omega
#print axioms point_storage
end P2775Temporal.Scan.FinalIntegration
