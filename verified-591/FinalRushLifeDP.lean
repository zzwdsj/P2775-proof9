import FinalRushLifeValues
namespace P2775Temporal.Scan.FinalIntegration.FinalRushLife
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal RushOwners
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

open RushFrontSafe
abbrev C := TraceFinal.Caps
def atD (s : C) (d : Data) : DHeap := ⟨arena s.rows, arena s.cur, d⟩
def cover (j : Job T W) (l : Log) (u : Nat) := ∃ w, AtStorage j l w ∧ u≤w
def settled (d : Data) (s : C) := sync (atD s d)

def update (d : Data) : Change → Data
  | .row op => {d with rs := (resultVec d.rs.1 (d.key,emptyRow zeroed) op,[])}
  | .cur op => {d with cs := (resultVec d.cs.1 d.arg op,[])}

theorem single (j : Job T W) {l : Log} (script : Script 0 (tape l) (batches j) (trims j))
    (p q : Log) (op : Op) (e : Change) (cut : l=p++op::q) (one : event op=[e])
    (d : Data) (h : settled d (replayCapacity p dpStart)) :
    let s := replayCapacity p dpStart
    let z := update d e
    Run DStep (validD (cover j l)) (atD s d) (detail s [e]) (atD (change s e) z) ∧
    settled z (change s e) := by
  intro s z
  have life := (annotated_cut script p q op e cut one).1.1
  have val := all_moves script p op q e cut one
  have ok (x y : List Micro) (m : Arena) (split : effects s e=x++y)
      (eq : play (arena (focus s e)) x=some m) :
      cover j l (restCells s e+width e*(m.cap+m.next)) :=
    ⟨_,⟨p,op::q,cut,Or.inr ⟨op,q,e,x,y,m,rfl,one,split,eq,rfl⟩⟩,Nat.le_refl _⟩
  have r : d.rs.2=[] := List.eq_nil_of_length_eq_zero h.1.2
  have c : d.cs.2=[] := List.eq_nil_of_length_eq_zero h.2.2
  unfold z
  cases e with
  | row v =>
    have g := lift_buffers (cover j l) true (arena s.cur) life d h (by
      intro x y m f e
      change cover _ _ (22*(m.cap+m.next)+5*s.cur.cap)
      rw [Nat.add_comm]
      exact ok x y m f e)
    dsimp only at g
    rw [(fold_data ..).1] at g
    have eq : (effects s (.row v)).foldl (valueStep copyFull (d.key,emptyRow zeroed)) d.rs =
        (resultVec d.rs.1 (d.key,emptyRow zeroed) v,[]) := by
      have t := val d.rs.1 (d.key,emptyRow zeroed) h.1.1
      have h0 : d.rs=(d.rs.1,[]) := Prod.ext rfl r
      exact (congrArg (List.foldl (valueStep copyFull (d.key,emptyRow zeroed)) · (effects s (.row v))) h0).trans t
    rw [detail,detail,List.append_nil]
    simp only [s,dpStart] at eq
    rw [eq] at g
    exact g
  | cur v =>
    have g := lift_buffers (cover j l) false (arena s.rows) life d h (by
      intro x y m f e
      exact ok x y m f e)
    dsimp only at g
    rw [(fold_data ..).2] at g
    have eq : (effects s (.cur v)).foldl (valueStep copyItem d.arg) d.cs =
        (resultVec d.cs.1 d.arg v,[]) := by
      have t := val d.cs.1 d.arg h.2.1
      have h0 : d.cs=(d.cs.1,[]) := Prod.ext rfl c
      exact (congrArg (List.foldl (valueStep copyItem d.arg) · (effects s (.cur v))) h0).trans t
    rw [detail,detail,List.append_nil]
    simp only [s,dpStart] at eq
    rw [eq] at g
    exact g
#print axioms single

theorem boundary (j : Job T W) {l p q : Log} (cut : l=p++q) (d : Data) :
    cover j l (total (atD (replayCapacity p dpStart) d)) :=
  ⟨liveDP (replayCapacity p dpStart),⟨p,q,cut,.inl rfl⟩,Nat.le_refl _⟩
#print axioms boundary

theorem event_cases (op : Op) : event op=[] ∨ ∃ e, event op=[e] := by
  cases op <;> try exact .inl rfl
  simp only [event]
  split
  · exact .inr ⟨_,rfl⟩
  split
  · exact .inr ⟨_,rfl⟩
  · exact .inl rfl
#print axioms event_cases

theorem core_data (j : Job T W) {l : Log} (script : Script 0 (tape l) (batches j) (trims j))
    (p q : Log) (cut : l=p++q) (d : Data) (h : settled d (replayCapacity p dpStart)) :
    ∃ z, Run DStep (validD (cover j l)) (atD (replayCapacity p dpStart) d)
      (expandA (replayCapacity p dpStart) q) (atD (replayCapacity l dpStart) z) ∧
      settled z (replayCapacity l dpStart) := by
  induction q generalizing p d with
  | nil =>
    have b := boundary j cut d
    rw [List.append_nil] at cut
    subst l
    exact ⟨d,.nil ⟨h,b⟩,h⟩
  | cons op q ih =>
    let s := replayCapacity p dpStart
    have e : replayCapacity (p++[op]) dpStart=capacity s op := by
      rw [replayCapacity,List.foldl_append]; rfl
    have f : l=(p++[op])++q := by rw [List.append_assoc]; exact cut
    have v : (event op).foldl change s=capacity s op := by
      have t := (replay_tape [op] s).symm
      rw [tape,strip_cons,strip_nil,List.append_nil] at t
      exact t
    have g := observe_agree h op
    have b := boundary j cut d
    rw [expandA]
    rcases event_cases op with a|⟨x,a⟩
    · rw [a,List.foldl_nil] at v
      rw [a,detail,List.nil_append]
      have t := ih _ f (observe d op)
      rw [e,← v] at t
      obtain ⟨z,tail,endOk⟩ := t g
      rw [show capacity (replayCapacity p dpStart) op=s from v.symm]
      exact ⟨z,.cons ⟨h,b⟩ (.note _ _ _ _) tail,endOk⟩
    · rw [a,List.foldl_cons,List.foldl_nil] at v
      obtain ⟨u,w⟩ := single j script p q op x cut a _ g
      have t := ih _ f (update (observe d op) x)
      rw [e,← v] at t
      obtain ⟨z,tail,endOk⟩ := t w
      rw [a,show capacity (replayCapacity p dpStart) op=change s x from v.symm]
      exact ⟨z,.cons ⟨h,b⟩ (.note _ _ _ _) (u.cat tail),endOk⟩
#print axioms core_data

end P2775Temporal.Scan.FinalIntegration.FinalRushLife
