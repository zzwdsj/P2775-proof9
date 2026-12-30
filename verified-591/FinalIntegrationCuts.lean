import FinalIntegrationMoments
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem fits_after (c : Carry) (b : Phys.Batch) : b.2≤(carryStep c b).cap.2 := by
  have h := grow ⟨0,max c.cap.2 b.1,0⟩ b.2 (Nat.zero_le _)
  simpa only [h.1,Nat.zero_add] using h.2.1
#print axioms fits_after

theorem prior_cons (l : List Phys.Batch) (b : Phys.Batch) :
    prior (l++[b])=carryStep (prior l) b := by rw [prior,List.foldl_append]; rfl
#print axioms prior_cons

theorem Script.along {n : Nat} {es : List Change} {bs : List Phys.Batch} {ts : List Nat}
    (h : Script n es bs ts) {j : Job T W} (l r : List Phys.Batch)
    (eq : batches j=l++bs++r) (bound : n≤(prior l).cap.2) :
    Along (Point j) ((prior l).atSize n) es := by
  induction h generalizing l r with
  | nil => intro x e y h; cases x <;> contradiction
  | clear old =>
    rw [List.append_nil] at eq
    exact along_one (.last l r old eq bound)
  | @beginPass es bs ts k _ ih =>
    have e : batches j=l++(0,k)::(bs++r) := by simpa only [List.append_assoc,List.cons_append] using eq
    apply along_app
    · apply along_push
      intro i hi
      rw [push_cur]
      have m := Point.during l _ _ e (.send i hi)
      simp only [sending,Nat.max_zero] at m
      exact m
    · rw [carry_entry,← prior_cons]
      exact ih (l++[(0,k)]) r (by simp [eq]) (by rw [prior_cons]; exact fits_after (prior l) (0,k))
  | @emit es bs ts old b _ ih =>
    have e : batches j=l++b::(bs++r) := by simpa only [List.append_assoc,List.cons_append] using eq
    apply along_app (along_flush e old bound)
    rw [carry_flush,← prior_cons]
    exact ih (l++[b]) r (by simp [eq]) (by rw [prior_cons]; exact fits_after _ _)
  | @shrink es bs ts old b k le _ ih =>
    have e : batches j=l++b::(bs++r) := by simpa only [List.append_assoc,List.cons_append] using eq
    apply along_app
    · apply along_app (along_flush e old bound)
      rw [carry_flush]
      exact along_one (.during l _ b e (.trim k le))
    · rw [List.foldl_append,carry_flush,← prior_cons]
      exact ih (l++[b]) r (by simp [eq]) (by rw [prior_cons]; exact Nat.le_trans le (fits_after _ _))
  | @link old x y bs cs us vs f g ih ig =>
    apply along_app (ih l (cs++r) (by simp [eq]) bound)
    rw [f.run]
    have h : bs.foldl carryStep (prior l)=prior (l++bs) := by simp [prior,List.foldl_append]
    rw [h]
    exact ig (l++bs) r (by simp [eq]) (Nat.zero_le _)
#print axioms Script.along

def AtCut (j : Job T W) (x y : Log) :=
  let s := replayCapacity x (fresh (0,0) 0)
  match tape y with
  | [] => s=(prior (batches j)).atSize 0
  | e::_ => Point j s e

theorem all_cuts {j : Job T W} {x y : Log}
    (h : Script 0 (tape (x++y)) (batches j) (trims j)) : AtCut j x y := by
  have a := h.along (j:=j) [] [] (by simp) (Nat.zero_le _)
  have b := h.run initialCarry
  unfold AtCut
  simp only [tape,strip_app,replay_tape] at a b ⊢
  cases eq : strip event y with
  | nil =>
    rw [eq,List.append_nil] at b
    exact b
  | cons e es => exact a (strip event x) e es (by rw [eq])
#print axioms all_cuts
end P2775Temporal.Scan.FinalIntegration
