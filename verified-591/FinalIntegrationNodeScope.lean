import FinalIntegrationSearchTree
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- The allocator constructs both key vectors in the tentative node.
-- Accepted nodes retain their identities. Set destruction uses insertion
-- order, which does not affect key payload counts.
inductive NodeOp where
  | alloc (z : Seed)
  | compare (z y : Seed)
  | keep (z : Seed)
  | reject (z : Seed)
  | free (z : Seed)

abbrev NodeState := List Seed × Option Seed
def payload (j : Job T W) (z : Seed) :=
  (seedVectors j z).yo.length+(seedVectors j z).yf.length
def nodeWork (j : Job T W) : NodeOp → Nat
  | .alloc z | .reject z | .free z => payload j z
  | .compare z y => (tupleRead (seedVectors j z) (seedVectors j y)).2
  | .keep _ => 0

def reportNode : NodeOp → Option (Seed × Bool)
  | .keep z => some (z,true)
  | .reject z => some (z,false)
  | _ => none

def nodeUse (j : Job T W) (s : NodeState) :=
  ((s.1++s.2.toList).map (fun z => nodeCells (seedVectors j z))).sum

inductive Transfer : NodeState → NodeOp → NodeState → Prop where
  | alloc (l z) : Transfer (l,none) (.alloc z) (l,some z)
  | compare {l z y} : y∈l → Transfer (l,some z) (.compare z y) (l,some z)
  | keep (l z) : Transfer (l,some z) (.keep z) (l++[z],none)
  | reject (l z) : Transfer (l,some z) (.reject z) (l,none)
  | free (z l) : Transfer (z::l,none) (.free z) (l,none)

inductive NodeRun (j : Job T W) : NodeState → List NodeOp → NodeState → Prop where
  | nil {s} : nodeUse j s≤seenCells j → NodeRun j s [] s
  | step {s e t l w} : nodeUse j s≤seenCells j → Transfer s e t →
      NodeRun j t l w → NodeRun j s (e::l) w

theorem NodeRun.cut {j : Job T W} {s t l} (h : NodeRun j s l t)
    (p q : List NodeOp) (eq : l=p++q) :
    ∃ m, NodeRun j s p m ∧ nodeUse j m≤seenCells j ∧ NodeRun j m q t := by
  subst l
  induction p generalizing s with
  | nil =>
    have f : nodeUse j s≤seenCells j := by cases h <;> assumption
    exact ⟨_,.nil f,f,h⟩
  | cons e p ih =>
    cases h with
    | step f a g =>
      obtain ⟨m,x,y,z⟩ := ih g
      exact ⟨m,.step f a x,y,z⟩
#print axioms NodeRun.cut

def inScope (i : Invocation) (p : List Event) :=
  (p.filterMap (selected false)).filter fun x => decide (invocation x=i)

def nodeBlock (j : Job T W) (p : List Event) (z : Seed) (b : Bool) :=
  let visits := (treeRefs j p z).val.map fun i => NodeOp.compare z ((liveNodes p z).get i)
  NodeOp.alloc z :: (visits ++ [if b then NodeOp.keep z else .reject z])

def nodeTape (j : Job T W) (i : Invocation) (p : List Event) : List Event → List NodeOp
  | [] => (inScope i p).map NodeOp.free
  | e::l =>
    (match e with
     | .note _ => []
     | .emplace z b => if invocation z=i then nodeBlock j p z b else []) ++
    nodeTape j i (p++[e]) l

def scopeSeeds (i : Invocation) (l : List Event) :=
  (l.filterMap (selected true)).filter fun z => decide (invocation z=i)

def scopeReports (i : Invocation) (l : List Event) :=
  (l.filterMap attempted).filter fun z => decide (invocation z.1=i)

def actualRead (j : Job T W) (a : ForwardTables) (z : Seed) :=
  readCost (seedVectors j z) (bindPath j a (treeRefs j) z)

theorem block_run (j : Job T W) (p : List Event) (z : Seed) (b : Bool)
    (space : nodeUse j (liveNodes p z,some z)≤seenCells j)
    {tail : List NodeOp} {s : NodeState}
    (run : NodeRun j (liveNodes p z++(if b then [z] else []),none) tail s) :
    NodeRun j (liveNodes p z,none) (nodeBlock j p z b++tail) s := by
  have h : nodeUse j (liveNodes p z,none)≤seenCells j := by
    simp [nodeUse,sum_append] at space ⊢
    omega
  rw [nodeBlock,List.cons_append,List.append_assoc,List.singleton_append]
  apply NodeRun.step h (.alloc ..)
  induction (treeRefs j p z).val with
  | nil =>
    cases b
    · rw [if_neg (by decide : ¬false=true),List.append_nil] at run
      exact .step space (.reject ..) run
    · exact .step space (.keep ..) run
  | cons i l ih => exact .step space (.compare (List.get_mem _ i)) ih
#print axioms block_run

theorem block_charge (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {p q : List Event} {z : Seed} {b : Bool} (cut : traceKeys j a=p++.emplace z b::q) :
    (nodeBlock j p z b).filterMap reportNode=[(z,b)] ∧
    ((nodeBlock j p z b).map (nodeWork j)).sum+(if b then payload j z else 0)=actualRead j a z := by
  have e (is : List (Fin (liveNodes p z).length)) :
      (is.map fun i => NodeOp.compare z ((liveNodes p z).get i)).filterMap reportNode=[] := by
    induction is <;> simp_all only [List.map_cons,List.map_nil,List.filterMap_nil,List.filterMap_cons,
      reportNode]
  constructor
  · cases b <;> simp [nodeBlock,List.filterMap_append,e,reportNode]
  · rw [actualRead,readCost,(call_bound j u (treeRefs j) cut).1]
    cases b <;> simp only [nodeBlock,operandsAt,List.map_cons,List.map_append,List.map_nil,
      List.map_map,Function.comp_def,sum_append,List.sum_cons,List.sum_nil,if_true,if_false,
      Bool.false_eq_true,nodeWork,payload] <;> omega
#print axioms block_charge

theorem release_seen (j : Job T W) (l : List Seed)
    (ok : nodeUse j (l,none)≤seenCells j) :
    NodeRun j (l,none) (l.map NodeOp.free) ([],none) ∧
    (l.map NodeOp.free).filterMap reportNode=[] ∧
    ((l.map NodeOp.free).map (nodeWork j)).sum=(l.map (payload j)).sum := by
  induction l with
  | nil => exact ⟨.nil ok,rfl,rfl⟩
  | cons z l ih =>
    obtain ⟨r,x,y⟩ := ih (by simp [nodeUse] at ok ⊢; omega)
    exact ⟨.step ok (.free ..) r,x,by simp only [List.map_cons,List.sum_cons,nodeWork,y]⟩
#print axioms release_seen

theorem nodes_run (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    (i : Invocation) (p l : List Event) (cut : traceKeys j a=p++l)
    (fit : nodeUse j (inScope i p,none)≤seenCells j) :
    let ops := nodeTape j i p l
    NodeRun j (inScope i p,none) ops ([],none) ∧
    ops.filterMap reportNode=scopeReports i l ∧
    (ops.map (nodeWork j)).sum=((inScope i p).map (payload j)).sum+
      ((scopeSeeds i l).map (actualRead j a)).sum := by
  induction l generalizing p with
  | nil =>
    simpa only [nodeTape,scopeReports,scopeSeeds,List.filterMap_nil,List.filter_nil,List.map_nil,
      List.sum_nil,Nat.add_zero] using release_seen j (inScope i p) fit
  | cons e l ih =>
    have next := ih (p++[e]) (by simpa only [List.append_assoc,List.singleton_append] using cut)
    cases e with
    | note es =>
      have e : inScope i (p++[.note es])=inScope i p := by simp [inScope,selected]
      rw [e] at next
      exact next fit
    | emplace z b =>
      by_cases hi : invocation z=i
      · subst i
        have new : inScope (invocation z) (p++[.emplace z b])=
            liveNodes p z++(if b then [z] else []) := by
          cases b <;> simp [inScope,liveNodes,selected]
        have space : nodeUse j (liveNodes p z,some z)≤seenCells j :=
          (emplace_space j u p l z b cut (fun _ => []) (fun _ _ => Nat.zero_le _)).2.1
        rw [new] at next
        obtain ⟨run,rep,fee⟩ := next (by cases b <;> simp [nodeUse,sum_append] at space ⊢ <;> omega)
        obtain ⟨er,de⟩ := block_charge j u cut
        simp only [nodeTape,if_true,List.filterMap_append,er,List.map_append,sum_append,fee]
        refine ⟨block_run j p z b space run,?_,?_⟩
        · simp [rep,scopeReports,attempted]
        · change _=((liveNodes p z).map (payload j)).sum+_
          cases b <;> simp [scopeSeeds,selected,sum_append] at de ⊢ <;> omega
      · have old : inScope i (p++[.emplace z b])=inScope i p := by
          cases b <;> simp [inScope,selected,hi]
        rw [old] at next
        simpa [nodeTape,hi,scopeReports,scopeSeeds,attempted,selected] using next fit
#print axioms nodes_run

def seenTrace (j : Job T W) (a : ForwardTables) (i : Invocation) :=
  nodeTape j i [] (traceKeys j a)

theorem scope_filter (j : Job T W) (a : ForwardTables) (i : Invocation)
    (hi : i∈invocations j a) : scopeSeeds i (traceKeys j a)=ysFor j i := by
  rw [scopeSeeds,show (traceKeys j a).filterMap (selected true)=actualSeeds j a from
    (dispatch_eq j (fun _ => []) [] _).2.1,(invocation_order j).2]
  have nd := unique_scopes (a:=a) j
  generalize invocations j a=l at hi nd ⊢
  induction l with
  | nil => contradiction
  | cons k l ih =>
    obtain ⟨ne,t⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.filter_append]
    by_cases e : k=i
    · subst k
      rw [List.filter_eq_self.mpr (fun _ m => decide_eq_true (scope_of m)),
        List.filter_eq_nil_iff.mpr _,List.append_nil]
      intro z m eq
      obtain ⟨k,mk,hk⟩ := List.mem_flatMap.mp m
      exact ne (((scope_of hk).symm.trans (of_decide_eq_true eq)) ▸ mk)
    · rw [List.filter_eq_nil_iff.mpr _,List.nil_append]
      · exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm e)) t
      · intro z m eq
        exact e ((scope_of m).symm.trans (of_decide_eq_true eq))
#print axioms scope_filter

theorem seen_scope_cut (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {i : Invocation} (hi : i∈invocations j a) :
    let ops := seenTrace j a i
    ops.filterMap reportNode=scopeReports i (traceKeys j a) ∧
    (ops.map (nodeWork j)).sum=((ysFor j i).map (actualRead j a)).sum ∧
    ∀ l r, ops=l++r → ∃ m, NodeRun j ([],none) l m ∧ nodeUse j m≤seenCells j ∧
      NodeRun j m r ([],none) := by
  obtain ⟨r,x,y⟩ := nodes_run j u i [] (traceKeys j a) rfl (Nat.zero_le _)
  rw [scope_filter j a i hi] at y
  exact ⟨x,(y.trans (Nat.zero_add _)),r.cut⟩
#print axioms seen_scope_cut

def seenWork (j : Job T W) (a : ForwardTables) :=
  ((invocations j a).map fun i => ((seenTrace j a i).map (nodeWork j)).sum).sum

theorem seen_debit (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    seenWork j a=executedKeys j a (treeRefs j) ∧
    seenWork j a+unusedKeys j a (treeRefs j)=keyTotal j (bindPath j a (treeRefs j)) := by
  have h : seenWork j a=executedKeys j a (treeRefs j) := by
    rw [seenWork,executedKeys,(invocation_order j).2]
    generalize e : invocations j a=l
    have sub : ∀ i∈l, i∈invocations j a := e ▸ fun _ m => m
    clear e
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,sum_append,
        (seen_scope_cut j u (sub i (.head _))).2.1,ih (fun k m => sub k (.tail _ m))]
      rfl
  exact ⟨h,by rw [h,key_debit j u]⟩
#print axioms seen_debit

end P2775Temporal.Scan.FinalIntegration
