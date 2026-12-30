import FinalRushBillKeys
namespace P2775Temporal.Scan.FinalIntegration.FinalRushBill
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

theorem sum_le {α : Type} (xs : List α) (f g : α → Nat) (k : Nat)
    (h : ∀ x∈xs, f x≤k*g x) : (xs.map f).sum ≤ k*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x (.head _)) (ih (fun y m => h y (.tail _ m)))
#print axioms sum_le

theorem sub_sum {α : Type} (f : α → Nat) (p : α → Bool) (xs : List α) :
    ((xs.filter p).map f).sum≤(xs.map f).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons]; split <;> simp only [List.map_cons,List.sum_cons] <;> omega
#print axioms sub_sum

def weightCode (l : Code) := (l.map fun e => match e with
    | .note _ => 1 | .store _ => 2).sum

theorem issued_len (M : Nat) (l : Code) (v : Nat → Nat) :
    (issue M l v).1.length=weightCode l := by
  induction l generalizing v with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [issue,pre,List.length_append,List.length_cons,List.length_nil,ih,
      weightCode,List.map_cons,List.sum_cons]
#print axioms issued_len

theorem weight_add (l r : Code) : weightCode (l++r)=weightCode l+weightCode r := by
  simp only [weightCode,List.map_append,sum_append]
#print axioms weight_add

theorem note_len (l : Log) : weightCode (notes l)=l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change weightCode (notes [x] ++ notes xs)=_
    rw [weight_add,ih,List.length_cons,Nat.add_comm]
    rfl
#print axioms note_len

theorem offer_len (M H B : Nat) (x : Item) : weightCode (offer M H B x) ≤ 10 := by
  simp only [offer]
  repeat' split
  all_goals simp only [weight_add,note_len,List.length_cons,List.length_nil,show weightCode [.store x]=2 by rfl] <;> decide
#print axioms offer_len

theorem loop_le {α : Type} (tag : String) (f : α → TraceFinal.Run Bool)
    (body : α → Code) (xs : List α) (h : ∀ x, (f x).1.length≤15) :
    weightCode (loop tag f body xs) ≤ 16*(probes f xs).length +
      ((passed f xs).map fun k => weightCode (body k)).sum := by
  rw [← (probe_eq tag f body xs).1,passed]
  generalize probes f xs=l
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,weight_add,List.filterMap_cons,List.length_cons]
    simp only [Option.filter] at ih
    cases x with
    | none =>
      simp only [emitTest,note_len,List.length_cons,List.length_nil,Option.filter]
      omega
    | some x =>
      have := h x
      cases e : (f x).2 <;> simp only [emitTest,e,Bool.false_eq_true,if_false,if_true,
        weight_add,note_len,List.length_cons,Option.filter,List.map_cons,List.sum_cons,
        show weightCode []=0 by rfl] <;> omega
#print axioms loop_le

def gridCode (q : Grid) (a : ForwardTables) (M B : Nat) (es : Log) :=
  loop "a<len(A)" (outer q M B) (fun k =>
    loop "l<len(L)" (inner q a M B k) (fun l =>
      notes es ++ offer M (a.count holes 1) B (q.item k l)) q.ls) q.as

theorem grid_le (q : Grid) (a : ForwardTables) (M B : Nat) (es : Log) (e : es.length≤2) :
    weightCode (gridCode q a M B es) ≤ 16*trialCharge q a M B := by
  unfold gridCode trialCharge
  dsimp only
  rw [Nat.mul_add]
  refine Nat.le_trans (loop_le _ _ _ _ ?_) (Nat.add_le_add_left ?_ _)
  · intro k
    simp only [outer]
    split <;> simp
  · apply sum_le
    intro k _
    refine Nat.le_trans (loop_le _ _ _ _ ?test) ?count
    case count =>
      have h := map_cap (passed (inner q a M B k) q.ls)
        (fun l => weightCode (notes es ++ offer M (a.count holes 1) B (q.item k l))) 12
        (by intro l _; dsimp only; rw [weight_add,note_len]; have := offer_len M (a.count holes 1) B (q.item k l); omega)
      omega
    case test =>
      intro l
      simp only [inner,gate,pre,valOps]
      repeat' split
      all_goals simp only [List.length_append,List.length_cons,List.length_nil] <;> decide
#print axioms grid_le

-- A pair pays its loop step on every visit. After passing all gates, charge
-- the executed route and its exits plus the nested log, including init RMW.
def pairExtra (j : Job T W) (a : ForwardTables) (B : Nat) (f : Bool) (x : Ticket)
    (r z : Pay) :=
  let q := observedGrid j x r z
  1 + if (firstGuard j x r z).2 then
    if (fitsTest (actualBins j x) r z).2 then
      3 + if q.price+q.c>B then 0 else
        q.ready.length+q.locked.length+6+
        weightCode (gridCode q a (entryWidth j a) B (probeOps j f))
    else 0
  else 0

theorem pair_le (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) (f : Bool) (x : Ticket) (r z : Pay) :
    pairExtra j a B f x r z ≤ 16*pairCharge j a B x r z := by
  have h := grid_le (observedGrid j x r z) a (entryWidth j a) B (probeOps j f)
    (by cases f <;> simp [probeOps])
  rw [width_source j u] at h
  simp only [pairExtra,pairCharge,width_source j u]
  repeat' split
  all_goals omega
#print axioms pair_le

def missingGrid (j : Job T W) (a : ForwardTables) (B : Nat) : Section → Nat
  | .raw _ => 0
  | .call f x => (payments.map fun r => (payments.map (pairExtra j a B f x r)).sum).sum

theorem grids_le (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) :
    ((sections j a (entryWidth j a) B).map (missingGrid j a B)).sum ≤
      16*(((attemptsM j a).flatMap issued).map (paidPairs j a B)).sum := by
  have aux (l : List Section) (ok : ∀ x∈l.flatMap launched, x.1≤B) :
      (l.map (missingGrid j a B)).sum≤16*((l.flatMap launched).map (paidPairs j a B)).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons s l ih =>
      rw [List.flatMap_cons] at ok
      specialize ih (fun x m => ok x (List.mem_append_right _ m))
      rw [List.flatMap_cons,List.map_cons,List.sum_cons,List.map_append,sum_append,Nat.mul_add]
      apply Nat.add_le_add _ ih
      cases s with
      | raw c => exact Nat.le_refl _
      | call f x =>
        have hx := ok x (List.mem_append_left _ (.head _))
        simp only [missingGrid,launched,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          Nat.add_zero,paidPairs,if_neg (Nat.not_lt.mpr hx)]
        apply sum_le
        intro r _
        exact sum_le _ _ _ _ (fun z _ => pair_le j u B f x r z)
  have e := (section_order j u B).1
  have w := aux (sections j a (entryWidth j a) B) (by
    rw [e]; intro x m; exact of_decide_eq_true (List.mem_filter.mp m).2)
  rw [e] at w
  rw [(visits_eq j u).2.1]
  exact Nat.le_trans w (Nat.mul_le_mul_left _ (sub_sum ..))
#print axioms grids_le

end P2775Temporal.Scan.FinalIntegration.FinalRushBill
