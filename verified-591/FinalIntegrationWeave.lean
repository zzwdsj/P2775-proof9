import FinalIntegrationNodeFlow
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- Cut the code before interpreting store instructions. Raw notes on either
-- side of a key cannot mutate init. Only the successful side visits peer.
inductive Span where
  | pay (p : Pulse)
  | key (i : Invocation) (ops : List NodeOp)
  | beginObj (name : String)
  | endObj (name : String)

def emitted : Span → Code
  | .pay p => instr p
  | _ => []

def nodePart : Span → List NodeOp
  | .key _ l => l
  | _ => []

def payPart : Span → List Act
  | .pay p => owned p
  | _ => []

def spanUnits : Span → Nat
  | .pay p => units p
  | _ => 0

def paid (l : List Span) := (l.map spanUnits).sum

theorem paid_cat (l r : List Span) : paid (l++r)=paid l+paid r := by
  rw [paid,List.map_append,sum_append]; rfl
#print axioms paid_cat

def inject (ps : List Pulse) := ps.map Span.pay

theorem injected (ps : List Pulse) :
    (inject ps).flatMap emitted=ps.flatMap instr ∧
    (inject ps).flatMap payPart=ps.flatMap owned ∧
    (inject ps).flatMap nodePart=[] ∧ paid (inject ps)=measured ps := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons p ps ih =>
    simp only [inject,paid,measured,List.map_cons,List.sum_cons,List.flatMap_cons,emitted,
      payPart,nodePart,spanUnits,List.nil_append] at ih ⊢
    rw [ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    exact ⟨rfl,rfl,rfl,rfl⟩
#print axioms injected

def startsSet (es : Log) : Bool :=
  match es.getLast? with
  | some (.vector "seen" (.make 0)) => true
  | _ => false

def nextCandidate : List Event → Bool
  | .emplace .. :: _ => true
  | _ => false

-- Marker for the fork prologue. A deep prologue also contains the
-- preceding chain walk. Its reserve therefore begins conservatively early.
def prologue (es : Log) (l : List Event) : List Span :=
  if startsSet es then
    [.beginObj "other",.pay (.raw (notes es)),.beginObj "seen"] ++
      if nextCandidate l then [] else [.endObj "seen",.endObj "other"]
  else [.pay (.raw (notes es))]

def leaf (j : Job T W) (a : ForwardTables) (B : Nat) (w : Page) : List Span :=
  match w.now with
  | .note es => prologue es w.later
  | .emplace z b =>
    let i := invocation z
    let v := seedVectors j z
    let p := w.before++[w.now]
    let body := (eventSections j B w.now).tail
    [.beginObj "inner",.beginObj "peer",
      .pay (.raw (notes (collectRoots j.adj W.holes "inner" (tip z) none ++
        [.key i v.bit v.yo v.yf b]))),.key i (nodeBlock j w.before z b)] ++
      (if b then [Span.pay (.raw (notes
        (collectRoots j.adj W.holes "peer" (i.center W.robot) (some (tip z)))))] else []) ++
      inject (body.flatMap (sectionFlow j a (entryWidth j a) B)) ++
      [.endObj "peer",.endObj "inner",.key i (finishNodes i p w.later)] ++
      (if (scopeSeeds i w.later).length=0 then [.endObj "seen",.endObj "other"] else [])

def pageBill (j : Job T W) (a : ForwardTables) (B : Nat) (e : Event) :=
  (eventSections j B e).flatMap (sectionFlow j a (entryWidth j a) B)

theorem leaf_eq (j : Job T W) (a : ForwardTables) (B : Nat) (w : Page) :
    let s := leaf j a B w
    let c := pageBill j a B w.now
    s.flatMap emitted=c.flatMap instr ∧ s.flatMap payPart=c.flatMap owned ∧
    s.flatMap nodePart=(nodeBundles j w).flatMap Prod.snd ∧ paid s=measured c := by
  intro s c
  obtain ⟨p,e,l⟩ := w
  cases e with
  | note es =>
    simp only [s,leaf,prologue]
    repeat' split
    all_goals exact ⟨rfl,rfl,rfl,rfl⟩
  | emplace z b =>
    let tail := (eventSections j B (.emplace z b)).tail
    have h : c=Pulse.raw (compile j (fun _ => []) (.emplace z b))::
        tail.flatMap (sectionFlow j a (entryWidth j a) B) := rfl
    rw [h]
    simp only [s,leaf,nodeBundles]
    have u := injected (tail.flatMap (sectionFlow j a (entryWidth j a) B))
    unfold tail at u ⊢
    by_cases ending : (scopeSeeds (invocation z) l).length=0 <;> cases b <;>
      simp only [ending,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,paid_cat,
        emitted,payPart,nodePart,owned,instr,compile,if_true,Bool.false_eq_true,if_false,
        List.nil_append,List.append_nil,List.append_assoc,u.1,u.2.1,u.2.2.1,u.2.2.2,
        measured_cons,units,Nat.zero_add] <;>
      simp only [paid,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,spanUnits,units,
        Nat.zero_add,Nat.add_zero,and_self]
#print axioms leaf_eq

def entrySpans (j : Job T W) (a : ForwardTables) (B : Nat) :=
  let c := direct (j.adj.sideDepths W.holes W.robot++[0]) (entryWidth j a) (a.count holes 1) B
  Span.pay (.raw c) :: (pages [] (traceKeys j a)).flatMap (leaf j a B)

theorem spans_eq (j : Job T W) (a : ForwardTables) (B : Nat) :
    let M := entryWidth j a
    let s := entrySpans j a B
    let c := sections j a M B
    s.flatMap emitted=c.flatMap (eraseSection j a M B) ∧
    s.flatMap payPart=(c.flatMap (sectionFlow j a M B)).flatMap owned ∧
    s.flatMap nodePart=joinedNodes j a ∧ paid s=paySpent j a B := by
  intro M s c
  have aux (ws : List Page) :
      let l := ws.flatMap (leaf j a B)
      let p := (ws.map Page.now).flatMap (pageBill j a B)
      l.flatMap emitted=p.flatMap instr ∧ l.flatMap payPart=p.flatMap owned ∧
      l.flatMap nodePart=(ws.flatMap (nodeBundles j)).flatMap Prod.snd ∧ paid l=measured p := by
    induction ws with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons w ws ih =>
      obtain ⟨i,t,n,b⟩ := leaf_eq j a B w
      simp only [List.flatMap_cons,List.map_cons,List.flatMap_append,paid_cat,measured_cat,
        i,t,n,b,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,and_self]
  have e := aux (pages [] (traceKeys j a))
  dsimp only at e
  rw [(pages_exact ..).1] at e
  have w : c.flatMap (eraseSection j a M B)=
      (c.flatMap (sectionFlow j a M B)).flatMap instr := by
    rw [List.flatMap_assoc]
    exact congrArg List.flatten (List.map_congr_left fun t _ => (section_flow ..).symm)
  rw [w]
  have h : c.flatMap (sectionFlow j a M B)=
      Pulse.raw (direct (j.adj.sideDepths W.holes W.robot++[0]) M (a.count holes 1) B) ::
        (traceKeys j a).flatMap (pageBill j a B) := by
    rw [show c=sections j a M B by rfl,sections,List.flatMap_cons,List.flatMap_assoc]
    rfl
  rw [show paySpent j a B=measured (c.flatMap (sectionFlow j a M B)) by rfl,h]
  simp only [s,entrySpans,List.flatMap_cons,emitted,payPart,nodePart,instr,owned,
    List.nil_append,joinedNodes,bundles,e.1,e.2.1,e.2.2.1,measured_cons,units,M,Nat.zero_add]
  refine ⟨trivial,trivial,trivial,?_⟩
  simpa only [paid,List.map_cons,List.sum_cons,spanUnits,units,Nat.zero_add] using e.2.2.2
#print axioms spans_eq

-- Every span, including an empty span, has its exact issue interval.
structure Interval where
  span : Span
  log : Log

def schedule (M : Nat) : List Span → (Nat → Nat) → List Interval
  | [],_ => []
  | t::ts,v =>
    let r := issue M (emitted t) v
    ⟨t,r.1⟩ :: schedule M ts r.2

theorem schedule_eq (M : Nat) (l : List Span) (v : Nat → Nat) :
    (schedule M l v).map Interval.span=l ∧
    (schedule M l v).flatMap Interval.log=(issue M (l.flatMap emitted) v).1 := by
  induction l generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [schedule,List.map_cons,(ih _).1,List.flatMap_cons,List.flatMap_cons,issue_split,
      (ih _).2]
    exact ⟨rfl,rfl⟩
#print axioms schedule_eq

theorem schedule_cut (M : Nat) (l r : List Span) (v : Nat → Nat) :
    schedule M (l++r) v=schedule M l v++schedule M r (issue M (l.flatMap emitted) v).2 := by
  induction l generalizing v with
  | nil => rfl
  | cons t ts ih =>
    rw [List.cons_append,schedule,schedule,List.flatMap_cons,issue_split,List.cons_append]
    exact congrArg (List.cons _) (ih _)
#print axioms schedule_cut

theorem Scope.raise {k k' s l t} (h : Scope k s l t) (le : k≤k') : Scope k' s l t := by
  induction h with
  | nil u => exact .nil (Nat.le_trans u le)
  | step w _ ih =>
    refine .step ?_ ih
    cases w with
    | make x n b => exact .make x n (Nat.le_trans b le)
    | grow x v n c b g => exact .grow x v n c (Nat.le_trans b le) g
    | below x v y w n c b e g => exact .below x v y w n c (Nat.le_trans b le) e g
    | sort x v b => exact .sort x v (Nat.le_trans b le)
    | give x y v b => exact .give x y v (Nat.le_trans b le)
    | drop x v b e => exact .drop x v (Nat.le_trans b le) e
    | popArg x v w b e => exact .popArg x v w (Nat.le_trans b le) e
    | bump b => exact .bump (Nat.le_trans b le)
    | shift b => exact .shift (Nat.le_trans b le)
    | test n b => exact .test n (Nat.le_trans b le)
#print axioms Scope.raise

def woven (j : Job T W) (a : ForwardTables) (B : Nat) :=
  schedule (entryWidth j a) (entrySpans j a B) (fun _ => infCost)

def WeaveOK (j : Job T W) (a : ForwardTables) (B : Nat) (core : Log) :=
  let l := woven j a B
  let s := l.map Interval.span
  let n := T.vertices.length
  (∃ h t : Log, h.length=4 ∧ (entries j.adj W.robot W.holes a B).1=h++l.flatMap Interval.log++t) ∧
  s.flatMap nodePart=joinedNodes j a ∧
  s.flatMap payPart=((tickets j).filter (fun x => decide (x.1≤B))).flatMap (ticketTape j B) ∧
  paid s≤((tickets j).map (payLimit j a B)).sum ∧
  ∀ dp, AtStorage j core dp →
    ∀ p q, s.flatMap nodePart=p++q →
    ∀ r t, s.flatMap payPart=r++t →
    ∃ m h K, NodeRun j ([],none) p m ∧ NodeRun j m q ([],none) ∧
      Scope K [] r h ∧ Scope K h t [] ∧
      resident j-seenCells j+nodeUse j m+branchSpace n+used h+dp≤1572*(n*n)

theorem weave_ok (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) {core : Log} (cover : CombinedCuts j a core) : WeaveOK j a B core := by
  unfold WeaveOK
  intro l s n
  have run := schedule_eq (entryWidth j a) (entrySpans j a B) (fun _ => infCost)
  have se : s=entrySpans j a B := run.1
  obtain ⟨code,act,nodes,bill⟩ := spans_eq j a B
  obtain ⟨acts,price⟩ := sections_measured j u B
  rw [se,nodes,act,acts,bill]
  refine ⟨?_,rfl,rfl,price,?_⟩
  · obtain ⟨_,h,w,e⟩ := section_order j u B
    rw [e,← code,← run.2]
    simp only [List.append_assoc]
    exact ⟨h,_,w,rfl⟩
  intro dp mem p q np r t ap
  obtain ⟨m,m1,mc,m2⟩ := (global_nodes j u).2.1.cut p q np
  obtain ⟨w,st,le,lim,_⟩ := cover dp mem
  let K := 1572*(n*n)-(resident j+branchSpace n+dp)
  have sub : branchSpace n≤localCells j a .fork := by
    change branchSpace n≤branchSpace n+4*(n+1)+4*n+2*(n+1)
    omega
  have base := (lim .fork trivial).2
  have stack : Scope K [] (((tickets j).filter (fun x => decide (x.1≤B))).flatMap
      (ticketTape j B)) [] := by
    apply scope_many _ _ _ _ (Nat.zero_le _)
    intro z hz
    obtain ⟨mem,paid⟩ := List.mem_filter.mp hz
    obtain ⟨site,k,h,b,s,_⟩ := ticket_scope j u B mem (of_decide_eq_true paid)
    have bound := (lim site h).2
    exact s.raise (by unfold K n; omega)
  obtain ⟨h,hr,hh,ht⟩ := stack.cut r t ap
  have seen : seenCells j≤resident j := by unfold resident; dsimp only; omega
  exact ⟨m,h,K,m1,m2,hr,ht,by unfold K n at *; omega⟩
#print axioms weave_ok

end P2775Temporal.Scan.FinalIntegration
