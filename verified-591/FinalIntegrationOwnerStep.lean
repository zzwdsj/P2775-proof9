import FinalIntegrationRelocate
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def arena (v : Vec) : Arena := ⟨v.size,v.cap,0,0⟩

def micro (v : Vec) : VecOp → List Micro
  | .push i => (if v.size<v.cap then [] else relocate v.size v.push.cap)++[.construct i]
  | .clear n => retire n 0
  | .resize k => retire v.size k
  | .reserveIf k => if v.cap<k then relocate v.size k else []
  | .drop => retire v.size 0 ++ [.release]
  | _ => []

theorem owner_steps (v : Vec) (op : VecOp) (fit : v.size≤v.cap) (ok : proper v op) :
    Life (v.cap+extra v op) (arena v) (micro v op) (arena (applyVec v op)) := by
  cases op <;> simp only [proper] at ok
  case push i =>
    subst i
    by_cases h : v.size<v.cap
    · simp only [micro,if_pos h,List.nil_append,extra,applyVec,Vec.push,arena,Nat.lt_irrefl,if_false]
      exact .step (by simp [Fits,fit]) (by simp [microStep,h]) (.nil (by simp [Fits]; omega))
    · have lt : v.cap<max 1 (2*v.cap) := by omega
      simp only [micro,if_neg h,extra,applyVec,Vec.push,arena,if_pos lt]
      exact (relocate_steps fit lt (Nat.le_refl _)).join
        (.step (by simp [Fits]; omega) (by simp [microStep,show v.size<max 1 (2*v.cap) by omega])
          (.nil (by simp [Fits]; omega)))
  case clear n =>
    subst n
    exact retire_steps fit (Nat.le_refl 0) (Nat.le_add_right _ _) 0 (Nat.zero_le _)
  case resize k =>
    exact retire_steps fit (Nat.le_refl 0) (Nat.le_add_right _ _) k ok
  case reserveIf k =>
    by_cases h : v.cap<k
    · simp only [micro,extra,arena,applyVec,Nat.max_eq_right (Nat.le_of_lt h),if_pos h]
      exact relocate_steps fit h (Nat.le_refl _)
    · simp only [micro,extra,arena,applyVec,Nat.max_eq_left (Nat.le_of_not_gt h),
        if_neg h,Nat.lt_irrefl,if_false]
      exact .nil (by simp [Fits,fit])
  all_goals contradiction
#print axioms owner_steps

theorem drop_steps (v : Vec) (fit : v.size≤v.cap) :
    Life v.cap (arena v) (micro v .drop) ⟨0,0,0,0⟩ := by
  exact (retire_steps fit (Nat.le_refl 0) (Nat.le_refl _) 0 (Nat.zero_le _)).join
    (.step (by simp [Fits]) (by simp [microStep]) (.nil (by simp [Fits])))
#print axioms drop_steps

def focus (s : TraceFinal.Caps) : Change → Vec
  | .row _ => s.rows
  | .cur _ => s.cur

def operand : Change → VecOp
  | .row op | .cur op => op

def width : Change → Nat
  | .row _ => 22
  | .cur _ => 5

def restCells (s : TraceFinal.Caps) : Change → Nat
  | .row _ => 5*s.cur.cap
  | .cur _ => 22*s.rows.cap

def effects (s : TraceFinal.Caps) (e : Change) := micro (focus s e) (operand e)

def OwnerPoint (j : Job T W) (s : TraceFinal.Caps) (e : Change) :=
  let v := focus s e
  let k := v.cap+extra v (operand e)
  let start := arena v
  let stop := arena (focus (change s e) e)
  Life k start (effects s e) stop ∧
  ∀ l r, effects s e=l++r → ∃ m w, play start l=some m ∧ Fits m k ∧ play m r=some stop ∧
    Storage j w ∧ restCells s e+width e*(m.cap+m.next)≤w ∧
    resident j+restCells s e+width e*(m.cap+m.next)≤1572*(T.vertices.length*T.vertices.length)

theorem owner_point {j : Job T W} {s : TraceFinal.Caps} {e : Change} (p : Point j s e) :
    OwnerPoint j s e := by
  obtain ⟨valid,w,st,lim⟩ := point_storage p
  have run : Life ((focus s e).cap+extra (focus s e) (operand e)) (arena (focus s e))
      (effects s e) (arena (focus (change s e) e)) := by
    cases e with
    | cur op => exact owner_steps _ op valid.1 valid.2.2
    | row op => exact owner_steps _ op valid.2.1 valid.2.2
  refine ⟨run,?_⟩
  intro l r eq
  obtain ⟨m,h,f,g⟩ := run.cut l r eq
  have bound : restCells s e+width e*(m.cap+m.next)≤w := by
    have q := f.2.2
    cases e <;> simp only [migrating,focus,operand,restCells,width,liveDP] at * <;> omega
  have a := (source_certificate j 0 _ (logged_passes j (fun _ _ => []) (by
    intro k z mem; exact Nat.zero_le _))).2.2 0 w .quiet st
  exact ⟨m,w,h,f,g,st,bound,by omega⟩
#print axioms owner_point

theorem consume_push (v : Vec) (i : Nat) :
    consumed (micro v (.push i))+2*v.moved=1+2*v.push.moved := by
  rw [micro,consume_join]
  split <;> rename_i h
  · simp [consumed,microCost,Vec.push,h]
  · rw [consume_relocate]
    simp [consumed,microCost,Vec.push,h]
    omega
#print axioms consume_push

theorem consume_reserve (v : Vec) (k : Nat) (z : v.size=0) :
    consumed (micro v (.reserveIf k))=0 := by
  rw [micro]
  split
  · rw [consume_relocate,z,Nat.mul_zero]
  · rfl
#print axioms consume_reserve

end P2775Temporal.Scan.FinalIntegration
