import FinalIntegrationFrames
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

variable {n K H i j B : Nat} {rs cs : List Layer} {raw L : Calls}
def isAdd : Op → Bool
  | .add .. => true
  | _ => false

def Clean (l : Log) := l.filter isAdd=[]

theorem clean_cat {l r} (h : Clean l) (k : Clean r) : Clean (l++r) := by
  unfold Clean at *
  rw [List.filter_append,h,k]; rfl
#print axioms clean_cat

theorem clean_each {α : Type} (l : List α) (f : α → Log)
    (h : ∀ x, Clean (f x)) : Clean (l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact clean_cat (h x) ih
#print axioms clean_each

def strictNote : TraceFinal.Instr → Bool
  | .note e => !isAdd e
  | _ => true

inductive Tight (a : ForwardTables) (K H j B : Nat) :
    Calls → Option LiveRows → Log → Option LiveRows → Prop where
  | done {s es} : Clean es → Tight a K H j B [] s es s
  | call {s t x xs es p} : Clean p →
      Tight a K H j B xs (maybeSave a zeroed K H j B x s).2 es t →
      Tight a K H j B (x::xs) s (p++(maybeSave a zeroed K H j B x s).1++es) t

theorem Tight.before {s t l es p} (h : Tight a K H j B l s es t) (c : Clean p) :
    Tight a K H j B l s (p++es) t := by
  cases h with
  | done e => exact .done (clean_cat c e)
  | call e g => simpa only [List.append_assoc] using Tight.call (clean_cat c e) g
#print axioms Tight.before

theorem Tight.join {s t u l r es fs} (h : Tight a K H j B l s es t)
    (g : Tight a K H j B r t fs u) : Tight a K H j B (l++r) s (es++fs) u := by
  induction h with
  | done e => exact g.before e
  | call e _ ih => rw [List.append_assoc]; exact .call e (ih g)
#print axioms Tight.join

theorem Tight.after {s t l es p} (h : Tight a K H j B l s es t) (c : Clean p) :
    Tight a K H j B l s (es++p) t := by
  simpa only [List.append_nil] using h.join (.done c)
#print axioms Tight.after

theorem Tight.exactAdds {s t l es} (h : Tight a K H j B l s es t) :
    es.filter isAdd=(saves a zeroed K H j B l s).1.filter isAdd := by
  induction h with
  | done e => exact e
  | @call s t x xs es p c _ ih =>
    unfold Clean at c
    rw [List.filter_append,List.filter_append,c,List.nil_append,ih]
    cases s with
    | none => cases xs <;> rfl
    | some s => rw [saves,pre,List.filter_append]; rfl
#print axioms Tight.exactAdds

theorem strict_interpret (a : ForwardTables) (K H j B : Nat) (c : Code) (s : Option LiveRows)
    (ok : c.all strictNote=true) :
    let q := interpret a zeroed K H j B c s
    Tight a K H j B (commits c) s q.1 q.2 := by
  induction c generalizing s with
  | nil => exact .done rfl
  | cons e c ih =>
    obtain ⟨f,t⟩ := Bool.and_eq_true_iff.mp ok
    cases e with
    | note op =>
      have g : Clean [op] := by
        simp [strictNote] at f
        simp [Clean,f]
      exact (ih s t).before g
    | store x =>
      cases s with
      | none => exact .call (p:=[]) rfl (ih none t)
      | some s => exact .call (p:=[]) rfl (ih (TraceFinal.save a zeroed K H j B s x).2 t)
#print axioms strict_interpret

theorem strict_ys (a : ForwardTables) (K H j B y : Nat) (xs : Calls) (s : Option LiveRows)
    (ok : ∀ x∈xs, atGuard a j B x=cppGuard B rs x) :
    let q := ys a zeroed K H j B y xs s
    Tight a K H j B (xs.takeWhile (cppGuard B rs)) s q.1 q.2 := by
  induction xs generalizing s y with
  | nil => exact .done rfl
  | cons x xs ih =>
    have g : Clean (gate a j B x).1 := by unfold gate; split <;> rfl
    intro q
    unfold q
    rw [ys.eq_def]
    simp only [gate_val,ok x (.head _),List.takeWhile_cons]
    split
    · have tail := ih (y+1) (maybeSave a zeroed K H j B x s).2 (fun z m => ok z (.tail _ m))
      cases s <;> exact .call (clean_cat (by rfl) g) tail
    · exact .done (clean_cat (by rfl) g)
#print axioms strict_ys

theorem clean_walk (l : List Int) (i : Nat) (q w : Int) : Clean (walkOps l i q w) := by
  induction l generalizing i q w with
  | nil => rfl
  | cons x l ih => rw [walkOps]; exact clean_cat rfl (ih ..)
#print axioms clean_walk

theorem clean_mode (i n T H : Nat) (cs : List Layer) (on : Bool) (c : FriendCache)
    (x : Request) (w : Int) : Clean (modeOps i n T H cs on c x w) := by
  unfold modeOps
  dsimp only
  repeat' first | exact clean_walk .. | rfl | apply clean_cat | split
#print axioms clean_mode

theorem strict_loop {α : Type} (tag : String) (f : α → TraceFinal.Run Bool) (body : α → Code)
    (xs : List α) (ok : ∀ x, (notes (f x).1).all strictNote=true) (h : ∀ x, (body x).all strictNote=true) :
    (loop tag f body xs).all strictNote=true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [loop]
    have e : (notes (.test tag true::(f x).1)).all strictNote=true :=
      Bool.and_eq_true_iff.mpr ⟨rfl,ok x⟩
    split <;> simp only [List.all_append,e,h,ih,List.all_nil,Bool.and_true]
#print axioms strict_loop

theorem station_strict (r : Layer) (T H : Nat) (L : Calls) :
    (stationCode r T H L).all strictNote=true := by
  have all {α : Type} (l : List α) (f : α → Code) (h : ∀ x, (f x).all strictNote=true) :
      (l.flatMap f).all strictNote=true := by
    induction l <;> simp_all only [List.flatMap_nil,List.flatMap_cons,List.all_append,List.all_nil,Bool.and_true]
  have app (l t : Code) (h : l.all strictNote=true) (e : t.all strictNote=true) : (l++t).all strictNote=true := by
    rw [List.all_append,h,e]; rfl
  unfold stationCode
  apply all
  rintro ⟨t,v⟩
  apply app _ _ rfl
  apply all
  intro d
  apply app _ _ rfl
  split
  · rfl
  apply app _ _ rfl
  apply all
  intro s
  apply all
  intro x
  apply app _ _ rfl
  apply strict_loop _ _ _ _ (fun _ => rfl)
  intro y
  apply app _ _ _ rfl
  apply app _ _ rfl
  apply all
  intro m
  rfl
#print axioms station_strict

theorem strict_modes (a : ForwardTables) (K H i n j B : Nat) (on : Bool) (cs rs : List Layer)
    (c : FriendCache) (xs : List Request) (s : Option LiveRows)
    (ok : ∀ e∈(cppEvents on i n cs c xs).1, ∀ x∈cppY i infCost cs rs e,
      atGuard a j B x=cppGuard B rs x) :
    let q := modes a zeroed K H i n j B (rs.map targets).sum (rs.map holes).sum on cs c xs s
    Tight a K H j B ((cppEvents on i n cs c xs).1.flatMap (cppY i B cs rs)) s q.1 q.2 := by
  induction xs generalizing c s with
  | nil => exact .done rfl
  | cons x xs ih =>
    simp only [cppEvents] at ok ⊢
    let z := cppRead on i n cs x c
    let u := cppExit i cs x.1.1 x.2
    let q : TraceFinal.Run (Option LiveRows) := if max 0 (-u.b)+u.need.toNat>((rs.map holes).sum:Int)
      then ([],s) else ys a zeroed K H j B 0 (yAt i (rs.map targets).sum (rs.map holes).sum cs (x,z.1)) s
    have head : Tight a K H j B (cppY i B cs rs (x,z.1)) s q.1 q.2 := by
      rw [← y_at]
      unfold q u
      split
      · rename_i e
        simp only [yAt,e,if_true,List.takeWhile_nil]
        exact .done rfl
      · exact strict_ys _ _ _ _ _ _ _ _ (by rw [y_all]; exact ok _ (.head _))
    have h := (head.join (ih z.2 q.2 (fun e m => ok e (.tail _ m)))).before
      (clean_mode i n (rs.map targets).sum (rs.map holes).sum cs on c x z.1)
    rw [List.flatMap_cons]
    simp only [modes,pre,q,u,z,List.append_assoc] at h ⊢
    exact h
#print axioms strict_modes

theorem clean_drain (K H : Nat) (buf : Buf) (i n : Nat) (loc : Locations) (ks : List RowKey) :
    Clean (TraceFinal.drain K H buf i n loc ks).1 := by
  induction ks generalizing i n loc with
  | nil => rfl
  | cons k ks ih =>
    rw [TraceFinal.drain]
    cases dump (buf i).v 0 (buf i).sz with
    | none => rfl
    | some l =>
      apply clean_cat (by rfl)
      apply clean_cat _ (ih ..)
      unfold emitOps
      exact clean_cat (clean_each _ _ (fun _ => rfl)) rfl
#print axioms clean_drain

theorem Tight.advance {s l} {q : TraceFinal.Run (Option LiveRows)}
    (h : Tight a K H j B l s q.1 q.2) (old : Nat) :
    Tight a K H j B l s (bindRun q (TraceFinal.advance K H old)).1 q.2 := by
  unfold bindRun
  split
  · exact h
  · exact h.after (clean_cat (clean_cat rfl (clean_drain ..)) rfl)
#print axioms Tight.advance

theorem clean_prefix (l : List Nat) : Clean (prefixOps "p" l) := by
  unfold prefixOps
  exact clean_cat (clean_cat rfl (clean_each _ _ fun _ => rfl)) rfl
#print axioms clean_prefix

theorem clean_first (k : Nat) (cs : List Layer) : Clean (firstOps k cs) ∧
    Clean (cs.map fun r => Op.read "h[line]" r.idx r.realHole.toNat) := by
  induction cs generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons r cs ih =>
    refine ⟨?_,(ih k).2⟩
    rw [firstOps]
    split
    · rfl
    · exact clean_cat rfl (ih (k+1)).1
#print axioms clean_first

theorem clean_condition (l : List (String × Bool)) : Clean (condition l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x
    rw [condition]
    split
    · exact ih
    · rfl
#print axioms clean_condition

theorem clean_scores (j : Nat) (C : Option Nat) (xs : Calls) (i c : Nat) :
    Clean (scanScores a j C xs i c) := by
  induction xs generalizing i c with
  | nil => rfl
  | cons x xs ih =>
    cases C <;> rw [scanScores]
    all_goals repeat' first | exact ih .. | rfl | apply clean_cat | split
#print axioms clean_scores

theorem clean_limit (i n : Nat) (p : Trials) (cs : List Layer) (cur : Calls) (B : Nat) :
    Clean (limitOps a i n p cs cur B) := by
  unfold limitOps
  dsimp only
  repeat' first | exact clean_condition _ | exact clean_scores .. | rfl | apply clean_cat | split
#print axioms clean_limit

theorem clean_terminal (r : Layer) (B v : Nat) (l : Calls) : Clean (terminal r B v l).1 := by
  induction l generalizing v with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [terminal]
    apply clean_cat _ (ih _)
    unfold terminalOne
    dsimp only
    repeat' first | rfl | split
#print axioms clean_terminal

def ExactPart (a : ForwardTables) (n K H : Nat) (v : Part) :=
  let es := expand a zeroed n K H v
  let full := fun j B l => ∃ t, Tight a K H j B l (some (liveStart zeroed blank.loc)) es t
  match v with
  | .st i B r tail L => full i B (cppStation r tail L)
  | .co i B _ cs tail L => full (i+cs.length-1) B (cppCorridor i n B cs tail L)
  | _ => Clean es

theorem exact_station {r : Layer} (u : Located a n (i+1) rs) :
    ExactPart a n K H (.st i B r rs L) := by
  let c := stationCode r (a.count targets (i+1)) (a.count holes (i+1)) L
  have h := strict_interpret a K H i B c (some (liveStart zeroed blank.loc)) (station_strict ..)
  have e : commits c=cppStation r rs L := (station_raw ..).trans (u.station ..)
  rw [e] at h
  exact ⟨_,(((h.advance L.length).before (clean_prefix r.side)).before (by rfl)).after (by rfl)⟩
#print axioms exact_station

theorem exact_chain {p : Trials} (loc : Located a n (i+cs.length-1+1) rs)
    (ok : checked a n K H (.co i B p cs rs L)) : ExactPart a n K H (.co i B p cs rs L) := by
  let j := i+cs.length-1
  let on := decide (8≤cs.length ∧ 64≤L.length)
  have g := ok.2.2.1
  have tests : ∀ e∈(cppBatch i n cs L).1, ∀ x∈cppY i infCost cs rs e, atGuard a j B x=cppGuard B rs x := by
    intro e m x mx
    rw [← gate_val]
    exact (prefix_gate g (List.mem_flatMap.mpr ⟨e,m,mx⟩) B).1
  have h := strict_modes a K H i n j B on cs rs (fun _ => -1) (cppQueries i cs L)
    (some (liveStart zeroed blank.loc)) tests
  rw [← loc.counts targets,← loc.counts holes] at h
  have t := h.advance L.length
  refine ⟨_,((((t.before ?_).after (by rfl)).before (by rfl)).after (clean_limit ..)).after ?_⟩
  · have z := clean_first i cs
    repeat' first | exact z.1 | exact z.2 | rfl | apply clean_cat | split
  · split
    · exact clean_cat (clean_cat rfl (clean_scores ..)) rfl
    · rfl
#print axioms exact_chain

theorem no_extra_add (q : LoopPlan rs) (loc : Located a n i rs) (pos : 0<i) (p : Trials) :
    ∀ v∈pieces a n i p q L B, checked a n K H v → ExactPart a n K H v := by
  induction q generalizing i L B p with
  | last =>
    rw [pieces]
    split <;> intro v m _ <;> obtain rfl := List.mem_singleton.mp m
    · rfl
    · exact clean_cat (clean_cat (clean_cat rfl (clean_prefix _)) (clean_terminal ..)) rfl
  | @station r tail g bit t ih =>
    rw [pieces]
    split
    · intro v m _; obtain rfl := List.mem_singleton.mp m; rfl
    have next : Located a n (i+1) tail := Located.next (cs:=[r]) (rs:=tail) loc
    intro v m ok
    rcases List.mem_cons.mp m with rfl|m
    · exact exact_station next
    · exact ih next (by omega) p _ m ok
  | @chain cs tail ne pl edge t ih =>
    rw [pieces]
    split
    · intro v m _; obtain rfl := List.mem_singleton.mp m; rfl
    intro v m ok
    rcases List.mem_cons.mp m with rfl|m
    · have u : Located a n (i+cs.length-1+1) tail := by
        rw [show i+cs.length-1+1=i+cs.length by omega]
        exact loc.next
      exact exact_chain u ok
    · split at m <;> exact ih loc.next (by omega) _ _ m ok
#print axioms no_extra_add

end P2775Temporal.Scan.FinalIntegration
