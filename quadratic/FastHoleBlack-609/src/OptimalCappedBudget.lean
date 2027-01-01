import OptimalBlackCap
namespace OptimalCappedBudget
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open TeachingOptFilter TeachingChoiceTrace OptimalStrictChoice OptimalBlackCap

def leafFlag {T:RootedTree} (G:Scan.Adj T) (W:World) : Bool :=
  decide (G.kids W.robot=[])

def cap {T:RootedTree} (G:Scan.Adj T) (W:World) := M T W (leafFlag G W)

theorem every_cut {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    {a l b:Nat} {c f:Int} {pre post:List (Layer×Pick)} {t:State}
    (entry:Label.mk ⟨a,l,b⟩ c∈entranceLabels G W.robot W.holes)
    (g:StrictChoice ⟨a,l,b⟩ (pre++post) f t) (fin:Finished t)
    (shape:(pre++post).map Prod.fst=Scan.rows T W.robot W.holes) :
    ∃ u cp cq, StrictChoice ⟨a,l,b⟩ pre cp u ∧ StrictChoice u post cq t ∧ cp+cq=f ∧
      u.a.toNat+u.l.toNat≤cap G W ∧ u.b.toNat≤cap G W := by
  by_cases hk:G.kids W.robot=[]
  · simpa [cap,leafFlag,hk] using optimal_leaf_cut G vs ns va ha hk entry g fin shape
  · simpa [cap,leafFlag,hk] using optimal_cut G vs ns va ha entry g fin shape

theorem initial_cut {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    {a l b:Nat} {c f:Int} {choices:List (Layer×Pick)} {t:State}
    (entry:Label.mk ⟨a,l,b⟩ c∈entranceLabels G W.robot W.holes)
    (g:StrictChoice ⟨a,l,b⟩ choices f t) (fin:Finished t)
    (shape:choices.map Prod.fst=Scan.rows T W.robot W.holes) :
    a+l≤cap G W ∧ b≤cap G W := by
  have gg : StrictChoice ⟨a,l,b⟩ ([]++choices) f t := g
  have sh : ([]++choices).map Prod.fst=Scan.rows T W.robot W.holes := shape
  obtain ⟨u,p,q,empty,tail,eq,k,d⟩ :=
    every_cut G vs ns va ha entry gg fin sh
  cases empty
  simpa using And.intro k d

def CappedWitness {T:RootedTree} (G:Scan.Adj T) (W:World) (B:Nat) :=
  ∃ a l b : Nat, ∃ c f : Int, ∃ choices : List (Layer×Pick), ∃ t : State,
    Label.mk ⟨a,l,b⟩ c∈entranceLabels G W.robot W.holes ∧
    a+l≤cap G W ∧ b≤cap G W ∧
    StrictChoice ⟨a,l,b⟩ choices f t ∧
    Finished t ∧ choices.map Prod.fst=Scan.rows T W.robot W.holes ∧
    c+f+T.dep W.robot≤(B:Int) ∧
    ∀ pre post, choices=pre++post →
      ∃ u cp cq, StrictChoice ⟨a,l,b⟩ pre cp u ∧ StrictChoice u post cq t ∧ cp+cq=f ∧
      u.a.toNat+u.l.toNat≤cap G W ∧ u.b.toNat≤cap G W

theorem capped_optimal_witness {T:RootedTree} {W:World} (G:Scan.Adj T) {B:Nat}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (sol:SolvesWithin T W B) (opt:TeachingOptFilter.Opt T W B) :
    CappedWitness G W B := by
  obtain ⟨a,l,b,c,f,choices,t,entry,g,fin,shape,cost⟩ := optimal_witness G vs ns va ha sol opt
  obtain ⟨hk,hb⟩ := initial_cut G vs ns va ha entry g fin shape
  refine ⟨a,l,b,c,f,choices,t,entry,hk,hb,g,fin,shape,by omega,?_⟩
  intro pre post eq
  rw [eq] at g shape
  exact every_cut G vs ns va ha entry g fin shape

theorem min_solution {T:RootedTree} {W:World} (B:Nat) (sol:SolvesWithin T W B) :
    ∃ k≤B, SolvesWithin T W k ∧ TeachingOptFilter.Opt T W k := by
  classical
  induction B using Nat.strongRecOn with
  | ind B ih =>
    by_cases op : TeachingOptFilter.Opt T W B
    · exact ⟨B,by omega,sol,op⟩
    · unfold TeachingOptFilter.Opt at op
      obtain ⟨k,hn⟩ := Classical.not_forall.mp op
      obtain ⟨hs,hlt⟩ := Classical.not_imp.mp hn
      obtain ⟨m,ml,hm,mo⟩ := ih k (by omega) hs
      exact ⟨m,by omega,hm,mo⟩

-- A true solution iff there is a single exact feasible E-to-terminal
-- original AF path through the clipped parameter domain. No global
-- optimum or "all parking unlock >=2" premise remains.
theorem capped_budget_iff {T:RootedTree} {W:World} (G:Scan.Adj T) {B:Nat}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true) :
    SolvesWithin T W B↔CappedWitness G W B := by
  constructor
  · intro sol
    obtain ⟨m,ml,sm,opt⟩ := min_solution B sol
    obtain ⟨a,l,b,c,f,choices,t,e,hk,hb,g,fin,shape,le,all⟩ :=
      capped_optimal_witness G vs ns va ha sm opt
    exact ⟨a,l,b,c,f,choices,t,e,hk,hb,g,fin,shape,by omega,all⟩
  · rintro ⟨a,l,b,c,f,choices,t,e,hk,hb,g,fin,shape,le,all⟩
    have eBest := (entrance_label_exact G vs ns va ha a l b c).mp e
    have best := (EBest_exact G vs ns va ha).mp eBest
    have run := chosen_greedy_forget (forget g fin)
    rw [shape] at run
    have w : BestLabelBudget G W B := ⟨_,best,f,run,le⟩
    exact (solves_init_best (G:=G) vs ns va ha B).mpr w

theorem capped_query {T:RootedTree} {W:World} (G:Scan.Adj T) {B:Nat}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (sol:SolvesWithin T W B) (offers : List StaticEntryClip.Entry) (inf:Int) :
    ∃ a l b : Nat, ∃ c : Int, Label.mk ⟨a,l,b⟩ c∈entranceLabels G W.robot W.holes ∧
      a+l≤cap G W ∧ b≤cap G W ∧
      StaticEntryClip.answer inf (offers.filterMap (StaticEntryClip.clip (cap G W))) a l b =
      StaticEntryClip.answer inf offers a l b := by
  obtain ⟨a,l,b,c,_,_,_,e,hk,hb,_,_,_,_,_⟩ := (capped_budget_iff G vs ns va ha).mp sol
  exact ⟨a,l,b,c,e,hk,hb,StaticEntryClip.exact_capped_E _ _ _ _ _ _ hk⟩

#print axioms every_cut
#print axioms initial_cut
#print axioms capped_optimal_witness
#print axioms min_solution
#print axioms capped_budget_iff
#print axioms capped_query
end OptimalCappedBudget

