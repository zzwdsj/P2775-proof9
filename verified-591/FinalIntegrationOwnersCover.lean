import FinalIntegrationExactSaves
namespace P2775Temporal.Scan.FinalIntegration
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open Phys TraceFinal
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {I : InputTree} {T : RootedTree} {W : World} {a : ForwardTables}

-- All explicit cuts, and every arena cut INSIDE an explicit change.
-- The bound is uniform over the actual lifetime cuts, so they need not
-- be synchronized artificially with a batch counter.
def AtStorage (j : Job T W) (core : Log) (s : Nat) :=
  ∃ x y, core=x++y ∧ (s=liveDP (replayCapacity x dpStart) ∨
    ∃ op t e l r m, y=op::t ∧ event op=[e] ∧
      let p := replayCapacity x dpStart
      effects p e=l++r ∧ play (arena (focus p e)) l=some m ∧
      s=restCells p e+width e*(m.cap+m.next))

theorem at_storage {j : Job T W} {core : Log} {s : Nat}
    (run : Script 0 (tape core) (batches j) (trims j))
    (h : AtStorage j core s) : ∃ w, Storage j w ∧ s≤w := by
  obtain ⟨x,y,rfl,cut⟩ := h
  rcases cut with rfl|⟨op,t,e,l,r,m,rfl,ev,eq,h,rfl⟩
  · obtain ⟨w,st,le,_⟩ := (cut_bound run).2
    exact ⟨w,st,le⟩
  · have point := all_cuts (x:=x) (y:=op::t) run
    simp only [AtCut,tape,strip_cons,ev,List.singleton_append] at point
    obtain ⟨a,w,p,_,_,st,b,_⟩ := (owner_point point).2 l r eq
    obtain rfl := Option.some.inj (h.symm.trans p)
    exact ⟨w,st,b⟩
#print axioms at_storage

def SeenScopes (j : Job T W) (a : ForwardTables) :=
  (∀ i∈invocations j a, let ops := seenTrace j a i
    ops.filterMap reportNode=scopeReports i (traceKeys j a) ∧
    (ops.map (nodeWork j)).sum=((ysFor j i).map (actualRead j a)).sum ∧
    ∀ l r, ops=l++r → ∃ m, NodeRun j ([],none) l m ∧ nodeUse j m≤seenCells j ∧
      NodeRun j m r ([],none)) ∧
  (∀ p q z b, traceKeys j a=p++.emplace z b::q → SearchResult j a p z b ∧
    let u := (invocation z).center W.robot
    GroupLife T.vertices.length W.holes (rootTrace j.adj W.holes "inner" (tip z) none) ∧
    (b=true → GroupLife T.vertices.length W.holes
      (rootTrace j.adj W.holes "peer" u (some (tip z))))) ∧
  ∀ v∈j.adj.kids W.robot, 3≤(j.adj.g (endpoint j.adj W.robot v).node).length →
    GroupLife T.vertices.length W.holes (rootTrace j.adj W.holes "other" W.robot (some v))

theorem actual_scopes (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes)) :
    SeenScopes j a := by
  refine ⟨fun _ h => seen_scope_cut j u h,?_,fun v _ _ =>
    (root_life j "other" W.robot (some v) j.vs j.ns).2⟩
  intro p q z b cut
  have sub := (emplace_space j u p q z b cut (fun _ => []) (fun _ _ => Nat.zero_le _)).1
  have mem := sub.subset (show z∈held p z by simp [held])
  obtain ⟨v,n,k⟩ := seed_site j.adj j.vs j.ns mem
  obtain ⟨y,t,_⟩ := (j.adj.kid v n).mp k
  exact ⟨seen_search_result j u cut,(root_life j "inner" _ none y t).2,
    fun _ => (root_life j "peer" _ _ v n).2⟩
#print axioms actual_scopes

def CombinedCuts (j : Job T W) (a : ForwardTables) (core : Log) :=
  ∀ dp, AtStorage j core dp → ∃ w, Storage j w ∧ dp≤w ∧
    (∀ site, here j a site → LocalSpace j (localCells j a site) ∧
       resident j+localCells j a site+dp≤1572*(T.vertices.length*T.vertices.length)) ∧
    ∀ i∈invocations j a, ∀ l r, seenTrace j a i=l++r →
      ∃ m, NodeRun j ([],none) l m ∧ NodeRun j m r ([],none) ∧
      ∀ d∈order j a zeroed, ∀ x∈(sections j a (entryWidth j a) d.2).flatMap launched,
      ∃ site K, here j a site ∧ LocalSpace j (localCells j a site) ∧
        ∀ p q, ticketTape j d.2 x=p++q →
          ∃ h, Scope K [] p h ∧ Scope K h q [] ∧
            resident j-seenCells j+nodeUse j m+branchSpace T.vertices.length+used h+dp≤
              1572*(T.vertices.length*T.vertices.length)

theorem owners_cover (j : Job T W) (u : Located a T.vertices.length 1 (rows T W.robot W.holes))
    {core : Log} (run : Script 0 (tape core) (batches j) (trims j)) :
    CombinedCuts j a core := by
  intro dp t
  obtain ⟨w,st,le⟩ := at_storage run t
  have bound (site : Site) (h : here j a site) :=
    (live_peak j (local_cover j u site h) st).2
  refine ⟨w,st,le,fun site h => ⟨local_cover j u site h,
    Nat.le_trans (Nat.add_le_add_left le _) (bound site h)⟩,?_⟩
  intro i hi l r eq
  obtain ⟨m,x,y,z⟩ := (seen_scope_cut j u hi).2.2 l r eq
  refine ⟨m,x,z,?_⟩
  intro d _ t mem
  rw [(section_order j u d.2).1] at mem
  obtain ⟨mt,b⟩ := List.mem_filter.mp mem
  obtain ⟨site,K,hs,c,r,_⟩ := ticket_scope j u d.2 mt (of_decide_eq_true b)
  refine ⟨site,K,hs,local_cover j u site hs,?_⟩
  intro p q e
  obtain ⟨h,a,k,g⟩ := r.cut p q e
  have lim := bound site hs
  have seen : seenCells j≤resident j := by unfold resident; dsimp only; omega
  exact ⟨h,a,g,by omega⟩
#print axioms owners_cover

def frontActs (n : Nat) : Part → List Act
  | .stop => []
  | .last r .. | .st _ _ r .. =>
    prefixActs .p r.side.length ++ [.drop .p (Phys.fresh 1 r.side.length)]
  | .co _ _ _ cs _ l =>
    if 8≤cs.length ∧ 64≤l.length then
      [.make .cache (cacheSpace n cs.length),.drop .cache (bulk (cacheSpace n cs.length))]
    else []

theorem front_scope (n : Nat) (v : Part) : Scope (locals n v) [] (frontActs n v) [] := by
  have p (k : Nat) : Scope (prefixLive k) []
      (prefixActs .p k ++ [.drop .p (Phys.fresh 1 k)]) [] := by
    have h := prefix_scope .p k [] (prefixLive k) (by simp [used])
    exact h.1.join (.step (.drop _ _ (by simpa [used] using h.2.1) (local_life 1 k).2.1)
      (.nil (Nat.zero_le _)))
  cases v with
  | stop => exact .nil (Nat.zero_le _)
  | last | st => exact p _
  | co i B t cs rs l =>
    simp only [locals,frontActs]
    split
    · exact .step (.make _ _ (by simp [used]))
        (.step (.drop _ _ (by simp [used,bulk]) (local_life _ 0).2.1) (.nil (Nat.zero_le _)))
    · exact .nil (Nat.zero_le _)
#print axioms front_scope

end P2775Temporal.Scan.FinalIntegration
