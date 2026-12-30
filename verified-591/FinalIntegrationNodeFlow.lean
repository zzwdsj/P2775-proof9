import FinalIntegrationTicketFlow
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- There is exactly one page per event, carrying its real prefix and suffix.
structure Page where
  before : List Event
  now : Event
  later : List Event

def pages (p : List Event) : List Event → List Page
  | [] => []
  | e::l => ⟨p,e,l⟩ :: pages (p++[e]) l

theorem pages_exact (p l : List Event) :
    (pages p l).map Page.now=l ∧ ∀ e∈pages p l, p++l=e.before++e.now::e.later := by
  induction l generalizing p with
  | nil => simp [pages]
  | cons e l ih =>
    rw [pages,List.map_cons,(ih _).1]
    refine ⟨rfl,fun w m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    · simpa only [List.append_assoc,List.singleton_append] using (ih _).2 w m
#print axioms pages_exact

-- Seen nodes are destroyed following the last y body of the invocation.
def finishNodes (i : Invocation) (p l : List Event) : List NodeOp :=
  if (scopeSeeds i l).length=0 then (inScope i p).map NodeOp.free else []

def nodeBundles (j : Job T W) (w : Page) : List (Invocation × List NodeOp) :=
  match w.now with
  | .note _ => []
  | .emplace z b => [(invocation z,nodeBlock j w.before z b ++
      finishNodes (invocation z) (w.before++[w.now]) w.later)]

def bundles (j : Job T W) (p l : List Event) := (pages p l).flatMap (nodeBundles j)

def extractNodes (i : Invocation) (xs : List (Invocation × List NodeOp)) :=
  (xs.filter fun x => decide (x.1=i)).flatMap Prod.snd

theorem no_nodes (j : Job T W) (i : Invocation) (p l : List Event)
    (empty : scopeSeeds i l=[]) :
    nodeTape j i p l=(inScope i p).map NodeOp.free := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | note log =>
      have h := ih (p++[.note log]) empty
      simpa only [nodeTape,List.nil_append,inScope,List.filterMap_append,List.filterMap_cons,
        selected,List.filterMap_nil,List.append_nil] using h
    | emplace z b =>
      by_cases h : invocation z=i
      · simp [scopeSeeds,selected,h] at empty
      have r : scopeSeeds i l=[] := by simpa [scopeSeeds,selected,h] using empty
      have eq : inScope i (p++[.emplace z b])=inScope i p := by
        cases b <;> simp [inScope,selected,h]
      rw [nodeTape,if_neg h,List.nil_append,ih _ r,eq]
#print axioms no_nodes

theorem projection_nodes (j : Job T W) (i : Invocation) (p l : List Event) :
    extractNodes i (bundles j p l)=
      if (scopeSeeds i l).length=0 then [] else nodeTape j i p l := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih =>
    have h := ih (p++[e])
    rw [bundles,pages,List.flatMap_cons,extractNodes,List.filter_append,List.flatMap_append]
    unfold extractNodes bundles at h
    rw [h]
    cases e with
    | note log => simp only [nodeBundles,List.filter_nil,List.flatMap_nil,List.nil_append,nodeTape,
        scopeSeeds,List.filterMap_cons,selected]
    | emplace z b =>
      by_cases hit : invocation z=i
      · subst i
        have ne : (scopeSeeds (invocation z) (.emplace z b::l)).length≠0 := by simp [scopeSeeds,selected]
        simp only [nodeBundles,List.filter_cons,decide_true,if_true,List.filter_nil,
          List.flatMap_cons,List.flatMap_nil,List.append_nil,if_neg ne,nodeTape,finishNodes]
        split
        · rename_i g
          rw [no_nodes j _ _ _ (List.length_eq_zero_iff.mp g),List.append_nil]
        · rw [List.append_nil]
      · have eq : scopeSeeds i (.emplace z b::l)=scopeSeeds i l := by simp [scopeSeeds,selected,hit]
        rw [eq]
        simp [nodeBundles,hit,nodeTape]
#print axioms projection_nodes

theorem bundle_ids (j : Job T W) (p l : List Event) :
    (bundles j p l).map Prod.fst=(l.filterMap (selected true)).map invocation := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih =>
    have r := ih (p++[e])
    unfold bundles at r ⊢
    rw [pages,List.flatMap_cons,List.map_append,r]
    cases e <;> rfl
#print axioms bundle_ids

theorem grouped_nodes (ids : List Invocation) (nd : ids.Nodup)
    (f : Invocation → List Seed) (ok : ∀ i, ∀ z∈f i, invocation z=i)
    (xs : List (Invocation × List NodeOp))
    (tags : xs.map Prod.fst=(ids.flatMap f).map invocation) :
    xs.flatMap Prod.snd=ids.flatMap (fun i => extractNodes i xs) := by
  induction ids generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons => contradiction
  | cons i ids ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.map_append] at tags
    let l := xs.take (f i).length
    let r := xs.drop (f i).length
    have a : l.map Prod.fst=(f i).map invocation := by
      rw [show l=xs.take (f i).length by rfl,List.map_take,tags]
      simp
    have b : r.map Prod.fst=(ids.flatMap f).map invocation := by
      rw [show r=xs.drop (f i).length by rfl,List.map_drop,tags]
      simp
    have one (x) (m : x∈l) : x.1=i := by
      have k := List.mem_map_of_mem (f:=Prod.fst) m
      rw [a] at k
      obtain ⟨z,h,e⟩ := List.mem_map.mp k
      exact e.symm.trans (ok _ _ h)
    have rest (x) (m : x∈r) : x.1≠i := by
      have k := List.mem_map_of_mem (f:=Prod.fst) m
      rw [b] at k
      obtain ⟨z,h,e⟩ := List.mem_map.mp k
      obtain ⟨y,m,g⟩ := List.mem_flatMap.mp h
      intro same
      exact ne (((ok _ _ g).symm.trans (e.trans same)) ▸ m)
    have eq : xs=l++r := (List.take_append_drop _ _).symm
    have fst : extractNodes i xs=l.flatMap Prod.snd := by
      rw [eq,extractNodes,List.filter_append,List.filter_eq_self.mpr
        (fun x m => decide_eq_true (one x m)),List.filter_eq_nil_iff.mpr
        (fun x m => by simp [rest x m]),List.append_nil]
    have snd : (ids.map fun k => extractNodes k xs)=(ids.map fun k => extractNodes k r) := by
      apply List.map_congr_left
      intro k m
      have g : i≠k := fun e => ne (e.symm ▸ m)
      rw [eq,extractNodes,List.filter_append,List.filter_eq_nil_iff.mpr
        (fun x h => by simp [one x h,g]),List.nil_append]
      rfl
    rw [List.flatMap_cons,fst,show ids.flatMap (fun k => extractNodes k xs)=
          ids.flatMap (fun k => extractNodes k r) from congrArg List.flatten snd,← ih nd r b]
    exact congrArg (List.flatMap Prod.snd) eq |>.trans (List.flatMap_append ..)
#print axioms grouped_nodes

theorem NodeRun.join {j : Job T W} {s t u l r} (h : NodeRun j s l t) (g : NodeRun j t r u) :
    NodeRun j s (l++r) u := by
  induction h with
  | nil => exact g
  | step b a _ ih => exact .step b a (ih g)
#print axioms NodeRun.join

def joinedNodes (j : Job T W) (a : ForwardTables) :=
  (bundles j [] (traceKeys j a)).flatMap Prod.snd

theorem global_nodes (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    let ns := joinedNodes j a
    ns=(invocations j a).flatMap (seenTrace j a) ∧
    NodeRun j ([],none) ns ([],none) ∧
    (ns.map (nodeWork j)).sum=seenWork j a ∧
    ∀ i, extractNodes i (bundles j [] (traceKeys j a))=seenTrace j a i := by
  intro ns
  have proj (i : Invocation) : extractNodes i (bundles j [] (traceKeys j a))=seenTrace j a i := by
    rw [projection_nodes,seenTrace]
    split
    · rename_i h
      rw [no_nodes _ _ _ _ (List.length_eq_zero_iff.mp h)]; rfl
    · rfl
  have e : ns=(invocations j a).flatMap (seenTrace j a) := by
    have tags := bundle_ids j [] (traceKeys j a)
    rw [show (traceKeys j a).filterMap (selected true)=actualSeeds j a from
        (dispatch_eq j (fun _ => []) [] _).2.1,(invocation_order j).2] at tags
    exact (grouped_nodes _ (unique_scopes j) (ysFor j) (fun _ _ h => scope_of h) _ tags).trans
      (congrArg List.flatten (List.map_congr_left (fun i _ => proj i)))
  refine ⟨e,?_,?_,proj⟩
  · rw [e]
    have aux (ids : List Invocation) (sub : ∀ i∈ids,i∈invocations j a) :
        NodeRun j ([],none) (ids.flatMap (seenTrace j a)) ([],none) := by
      induction ids with
      | nil => exact .nil (Nat.zero_le _)
      | cons i ids ih =>
        have h := (nodes_run j u i [] (traceKeys j a) rfl (Nat.zero_le _)).1
        exact h.join (ih fun y m => sub y (.tail _ m))
    exact aux _ fun _ m => m
  · rw [e]
    unfold seenWork
    induction invocations j a with
    | nil => rfl
    | cons i ids ih =>
      rw [List.flatMap_cons,List.map_append,sum_append,List.map_cons,List.sum_cons,ih]
#print axioms global_nodes

end P2775Temporal.Scan.FinalIntegration
