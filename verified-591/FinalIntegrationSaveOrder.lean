import FinalIntegrationCheckedPrefix
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i j B : Nat} {rs cs : List Layer} {raw L : Calls}

-- Exact call order and states, with the intervening tests retained.
inductive OrderedSaves (a : ForwardTables) (K H j B : Nat) :
    Calls → Option LiveRows → Log → Option LiveRows → Prop where
  | done (s) (es : Log) : OrderedSaves a K H j B [] s es s
  | call {s t x xs es} (before : Log) :
      OrderedSaves a K H j B xs (maybeSave a zeroed K H j B x s).2 es t →
      OrderedSaves a K H j B (x::xs) s (before++(maybeSave a zeroed K H j B x s).1++es) t

theorem OrderedSaves.before {s t l es} (h : OrderedSaves a K H j B l s es t) (p : Log) :
    OrderedSaves a K H j B l s (p++es) t := by
  cases h with
  | done => exact .done _ _
  | call q g => simpa only [List.append_assoc] using OrderedSaves.call (p++q) g
#print axioms OrderedSaves.before

theorem OrderedSaves.join {s t u l r es fs} (h : OrderedSaves a K H j B l s es t)
    (g : OrderedSaves a K H j B r t fs u) : OrderedSaves a K H j B (l++r) s (es++fs) u := by
  induction h with
  | done _ a => exact g.before a
  | call q _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .call q (ih g)
#print axioms OrderedSaves.join

theorem OrderedSaves.at_call {s t l es} (h : OrderedSaves a K H j B l s es t)
    (p q : Calls) (x : Item) (cut : l=p++x::q) :
    let v := p.foldl (pushChecked zeroed K H (atGuard a j B)) s
    ∃ left right, es=left++(maybeSave a zeroed K H j B x v).1++right := by
  subst l
  induction p generalizing s es with
  | nil => cases h with | call b h => exact ⟨_,_,rfl⟩
  | cons y p ih =>
    cases h with
    | @call _ _ _ _ rest b g =>
      have e : (maybeSave a zeroed K H j B y s).2=pushChecked zeroed K H (atGuard a j B) s y := by
        cases s with
        | none => unfold pushChecked; split <;> rfl
        | some s => exact save_val .. 
      rw [e] at g
      obtain ⟨l,r,eq⟩ := ih g
      refine ⟨(b++(maybeSave a zeroed K H j B y s).1)++l,r,?_⟩
      simp only [eq,List.foldl_cons,List.append_assoc]
#print axioms OrderedSaves.at_call

theorem interpret_order (a : ForwardTables) (K H j B : Nat) (c : Code) (s : Option LiveRows) :
    let q := interpret a zeroed K H j B c s
    OrderedSaves a K H j B (commits c) s q.1 q.2 := by
  induction c generalizing s with
  | nil => exact .done _ _
  | cons e c ih =>
    cases e with
    | note op => exact (ih s).before [op]
    | store x =>
      cases s with
      | none => exact .call [] (ih none)
      | some s => exact .call [] (ih (TraceFinal.save a zeroed K H j B s x).2)
#print axioms interpret_order

theorem ys_order (a : ForwardTables) (K H j B y : Nat) (xs : Calls) (s : Option LiveRows)
    (ok : ∀ x∈xs, atGuard a j B x=cppGuard B rs x) :
    let q := ys a zeroed K H j B y xs s
    OrderedSaves a K H j B (xs.takeWhile (cppGuard B rs)) s q.1 q.2 := by
  induction xs generalizing s y with
  | nil => exact .done _ _
  | cons x xs ih =>
    intro q
    unfold q
    rw [ys.eq_def]
    simp only [gate_val,ok x (.head _),List.takeWhile_cons]
    split
    · have tail := ih (y+1) (maybeSave a zeroed K H j B x s).2 (fun z m => ok z (.tail _ m))
      cases s <;> exact .call _ tail
    · exact .done _ _
#print axioms ys_order

theorem modes_order (a : ForwardTables) (K H i n j B : Nat) (on : Bool) (cs rs : List Layer)
    (c : FriendCache) (xs : List Request) (s : Option LiveRows)
    (ok : ∀ e∈(cppEvents on i n cs c xs).1, ∀ x∈cppY i infCost cs rs e,
      atGuard a j B x=cppGuard B rs x) :
    let q := modes a zeroed K H i n j B (rs.map targets).sum (rs.map holes).sum on cs c xs s
    OrderedSaves a K H j B ((cppEvents on i n cs c xs).1.flatMap (cppY i B cs rs)) s q.1 q.2 := by
  induction xs generalizing c s with
  | nil => exact .done _ _
  | cons x xs ih =>
    simp only [cppEvents] at ok ⊢
    let z := cppRead on i n cs x c
    let u := cppExit i cs x.1.1 x.2
    let q : TraceFinal.Run (Option LiveRows) := if max 0 (-u.b)+u.need.toNat>((rs.map holes).sum:Int)
      then ([],s) else ys a zeroed K H j B 0 (yAt i (rs.map targets).sum (rs.map holes).sum cs (x,z.1)) s
    have head : OrderedSaves a K H j B (cppY i B cs rs (x,z.1)) s q.1 q.2 := by
      rw [← y_at]
      unfold q u
      split
      · rename_i e
        simp only [yAt,e,if_true,List.takeWhile_nil]
        exact .done _ _
      · exact ys_order _ _ _ _ _ _ _ _ (by rw [y_all]; exact ok _ (.head _))
    have h := (head.join (ih z.2 q.2 (fun e m => ok e (.tail _ m)))).before
      (modeOps i n (rs.map targets).sum (rs.map holes).sum cs on c x z.1)
    rw [List.flatMap_cons]
    simp only [modes,pre,q,u,z,List.append_assoc] at h ⊢
    exact h
#print axioms modes_order

end P2775Temporal.Scan.FinalIntegration
