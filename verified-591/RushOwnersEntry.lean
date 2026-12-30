import RushOwnersPeak
namespace P2775Temporal.Scan.FinalIntegration.RushOwners
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

def entryOpen (m b : Nat) : List Act :=
  [.make .init (6*m*m),.make .base (b-1),.append .base (bulk (b-1)) 1] ++ prefixActs .p b

def entryClose (m b : Nat) : List Act :=
  [.drop .p (Phys.fresh 1 b),.drop .base (Phys.fresh (b-1) 1),.drop .init (bulk (6*m*m))]

def entryLimit (m b : Nat) := 6*m*m+4*b+prefixLive b

theorem entry_scope (m b : Nat) (pos : 0<b) :
    let s : Heap := [(.p,Phys.fresh 1 b),(.base,Phys.fresh (b-1) 1),(.init,bulk (6*m*m))]
    Scope (entryLimit m b) [] (entryOpen m b) s ∧
    Scope (entryLimit m b) s (entryClose m b) [] := by
  let t : Heap := [(.base,Phys.fresh (b-1) 1),(.init,bulk (6*m*m))]
  let K := entryLimit m b
  have z := local_life (b-1) 1
  have c := z.2.2.2.1
  have ok : used t+prefixLive b≤K := by
    simp only [t,used_cons,bulk,K,entryLimit]; change _+(_+0)+_≤_; omega
  have h := prefix_scope .p b t K ok
  have start : Scope K [] [.make .init (6*m*m),.make .base (b-1),
      .append .base (bulk (b-1)) 1] t := by
    refine .step (.make _ _ ?_) (.step (.make _ _ ?_) (.step (.grow _ _ _ _ ?_ z.1)
      (.nil (by change used t≤K; omega))))
    all_goals simp only [used,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,bulk,K,
      entryLimit]; omega
  exact ⟨start.join h.1,.step (.drop _ _ (Nat.le_trans h.2.1 ok) (local_life 1 b).2.1)
    (.step (.drop _ _ (by change used t≤K; omega) z.2.1)
      (.step (.drop _ _ (by simp [used,bulk,entryLimit]; omega) (local_life _ 0).2.1)
        (.nil (Nat.zero_le _))))⟩
#print axioms entry_scope

def rear (j : Job T W) (a : ForwardTables) (B : Nat) :=
  flow j a (entryWidth j a) B [] (traceKeys j a)

def directCode (j : Job T W) (a : ForwardTables) (B : Nat) :=
  direct (j.adj.sideDepths W.holes W.robot++[0]) (entryWidth j a) (a.count holes 1) B

def entryHead (j : Job T W) (a : ForwardTables) : Log :=
  let M := entryWidth j a
  [.read "line" 1 (T.par W.robot),.read "tasks" 1 (a.count targets 1),
   .calc "H M init" [baseSize j,M,6*M,6*M*M],.vector "init" (.make (6*M*M))]

def entryEnd (M : Nat) (v : Nat → Nat) : Log :=
  (TraceFinal.sweep M v (initStates M) 0).1 ++
    [.vector "p" .drop,.vector "base" .drop,.vector "init" .drop]

def entryLog (j : Job T W) (a : ForwardTables) (B : Nat) :=
  let M := entryWidth j a
  let z := issue M (directCode j a B ++ (rear j a B).flatMap (code j)) (fun _ => infCost)
  entryHead j a ++ z.1 ++ entryEnd M z.2

theorem entry_erases (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (B : Nat) : entryLog j a B=(entries j.adj W.robot W.holes a B).1 := by
  let M := entryWidth j a
  have eq : (rear j a B).flatMap (code j)=dispatch j.adj W.robot W.holes
      (atSeed j.adj W.robot W.holes a M B) [] (TraceFinal.stages j.adj W.robot W.holes a) :=
    (flow_exact j a M B [] (traceKeys j a)).1.trans
      ((event_sections j a M B (traceKeys j a)).1.trans (dispatched j u M B).1)
  rw [entryLog,eq]
  simp only [entryEnd,entries,List.append_assoc]
  rfl
#print axioms entry_erases

def Joint (j : Job T W) (a : ForwardTables) (core : Log) (B : Nat) :=
  let bs := rear j a B
  let ts := (tickets j).filter (fun x => decide (x.1≤B))
  let M := entryWidth j a
  bs.flatMap acts=ts.flatMap (ticketTape j B) ∧
  (∀ i, bs.flatMap (nodes i)=seenTrace j a i) ∧
  ∃ site K, here j a site ∧ branchSpace T.vertices.length+K≤localCells j a site ∧
    (∀ x y, bs.flatMap acts=x++y → ∃ t, Scope K [] x t ∧ used t≤K ∧ Scope K t y []) ∧
    ∀ p q, bs=p++q →
      let z := issue M (directCode j a B ++ p.flatMap (code j)) (fun _ => infCost)
      let w := issue M (q.flatMap (code j)) z.2
      entryLog j a B=entryHead j a ++ z.1 ++ w.1 ++ entryEnd M w.2 ∧
      ∃ t, ∃ m : Invocation → NodeState, Scope K [] (p.flatMap acts) t ∧ Scope K t (q.flatMap acts) [] ∧
        (∀ i, NodeRun j ([],none) (p.flatMap (nodes i)) (m i) ∧
          NodeRun j (m i) (q.flatMap (nodes i)) ([],none)) ∧
        ∀ dp, AtStorage j core dp →
          resident j-seenCells j+((invocations j a).map fun i => nodeUse j (m i)).sum+
            branchSpace T.vertices.length+used t+dp≤1572*(T.vertices.length*T.vertices.length)

theorem joint (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {core : Log} (cover : CombinedCuts j a core) (B : Nat) : Joint j a core B := by
  unfold Joint
  intro bs ts M
  have eq : ((traceKeys j a).flatMap (eventSections j B)).flatMap launched=ts :=
    (section_order j u B).1
  obtain ⟨e,s,K,h,b,r⟩ := tickets_scope j u B ts (fun x m =>
    ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩)
  have act : bs.flatMap acts=ts.flatMap (actualTape j B) :=
    (flow_exact j a M B [] (traceKeys j a)).2.trans (congrArg (List.flatMap _) eq)
  rw [← act] at r
  have ns (i : Invocation) : bs.flatMap (nodes i)=seenTrace j a i := by
    have v := (flow_nodes j a M B i [] (traceKeys j a)).1
    have emp : inScope i []=[] := rfl
    simpa only [emp,List.map_nil,ite_self,List.append_nil] using v
  refine ⟨act.trans e,ns,s,K,h,b,r.cut,?_⟩
  intro p q cut z w
  constructor
  · change entryLog j a B=_
    unfold entryLog
    dsimp only
    rw [show rear j a B=p++q from cut,List.flatMap_append,← List.append_assoc,issue_split]
    simp only [z,w,pre,M,List.append_assoc]
  · obtain ⟨t,left,fit,right⟩ := r.cut _ _ (show bs.flatMap acts=p.flatMap acts++q.flatMap acts by rw [cut,List.flatMap_append])
    have complete (i : Invocation) : (p++q).flatMap (nodes i)=seenTrace j a i := cut ▸ ns i
    have nc (i : Invocation) := (nodes_run j u i [] (traceKeys j a) rfl (Nat.zero_le _)).1.cut
      (p.flatMap (nodes i)) (q.flatMap (nodes i)) ((complete i).symm.trans List.flatMap_append)
    let m := fun i => Classical.choose (nc i)
    have l (i : Invocation) : NodeRun j ([],none) (p.flatMap (nodes i)) (m i) :=
      (Classical.choose_spec (nc i)).1
    refine ⟨t,m,left,right,fun i => ⟨l i,(Classical.choose_spec (nc i)).2.2⟩,?_⟩
    intro dp atDP
    obtain ⟨_,_,_,lim,_⟩ := cover dp atDP
    have mx := (lim s h).2
    have sum := all_nodes j u p q m complete (fun i _ => l i)
    have seen : seenCells j≤resident j := by unfold resident; dsimp only; omega
    omega
#print axioms joint

end P2775Temporal.Scan.FinalIntegration.RushOwners
