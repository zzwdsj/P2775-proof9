import OptimalInitStrict
namespace OptimalBlackCap
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open TeachingOptFilter TeachingChoiceTrace TeachingRunBridge OptimalStrictChoice OptimalInitStrict
open AFPhysicalHoleCap AFHoleGeometry

theorem best_same_entry {T:RootedTree} {W:World} (G:Scan.Adj T)
    {t:EntryState} {p B:Nat} {n:Int}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (off:ArithmeticOffer T W.robot W.holes t p)
    (run:GreedyRun (initial t) (Scan.rows T W.robot W.holes) n)
    (le:(p:Int)+n+T.dep W.robot≤B) (opt:Opt T W B) :
    ∃ a l b : Nat, ∃ c : Int, initial t=⟨a,l,b⟩ ∧
      Label.mk ⟨a,l,b⟩ c∈entranceLabels G W.robot W.holes ∧
      c+n+T.dep W.robot=(B:Int) := by
  have io := optimal_init G vs ns va ha off run le opt
  let v := Label.mk (initial t) p
  have full : FullLabel G W.robot W.holes v := ⟨t,p,io,rfl,rfl⟩
  have b1 := initial_width off vs ns va ha
  have b2 := run_capacity_af run
  have bd : InBounds T W.robot W.holes v :=
    ⟨b1.1,b2.1,b1.2,b2.2⟩
  obtain ⟨u,fullu,eq,cheap,minimal⟩ := min_full_label full
  have bu : InBounds T W.robot W.holes u := by unfold InBounds at bd ⊢; rwa [eq]
  have best : BestInitLabel G W.robot W.holes u := ⟨fullu,bu,minimal⟩
  obtain ⟨a,l,b,e,src⟩ := ESource_of_raw G ((raw_label_iff G vs ns va ha).mpr fullu)
  have ue : u=Label.mk ⟨a,l,b⟩ u.c := by cases u; simp_all
  have best' : BestInitLabel G W.robot W.holes (Label.mk ⟨a,l,b⟩ u.c) := by rwa [←ue]
  have eBest := (EBest_exact G vs ns va ha).mpr best'
  have lab := (entrance_label_exact G vs ns va ha a l b u.c).mpr eBest
  have st : initial t=⟨(a:Int),l,b⟩ := eq.symm.trans e
  have gc : GreedyRun u.v (Scan.rows T W.robot W.holes) n := by rw [eq]; exact run
  have nn := greedy_nonnegative run
  have uc := full_label_nonneg fullu
  have hcheap : u.c≤p := cheap
  let C := (u.c+n+T.dep W.robot).toNat
  have cb : BestLabelBudget G W C := ⟨u,best,n,gc,by dsimp [C]; omega⟩
  have sol : SolvesWithin T W C := (solves_init_best (G:=G) vs ns va ha C).mpr cb
  have too := opt C sol
  have exactCost : u.c+n+T.dep W.robot=(B:Int) := by dsimp [C] at too; omega
  exact ⟨a,l,b,u.c,st,lab,exactCost⟩

-- A single globally optimal exact actual E entry and the same original
-- AF choice trace, with its genuine elapsed fee. No low-lock predicate
-- is a premise: it is obtained from physical optimality.
def Witness {T:RootedTree} (G:Scan.Adj T) (W:World) (B:Nat) :=
  ∃ a l b : Nat, ∃ c f : Int, ∃ choices : List (Layer×Pick), ∃ u : State,
    Label.mk ⟨a,l,b⟩ c∈entranceLabels G W.robot W.holes ∧
    StrictChoice ⟨a,l,b⟩ choices f u ∧
    Finished u ∧ choices.map Prod.fst=Scan.rows T W.robot W.holes ∧
    c+f+T.dep W.robot=(B:Int)

theorem optimal_witness {T:RootedTree} {W:World} (G:Scan.Adj T) {B:Nat}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (sol:SolvesWithin T W B) (opt:Opt T W B) :
    Witness G W B := by
  obtain ⟨t,p,rs,f,off,g,shape,high,le⟩ :=
    global_ordinary_only_unlock vs ns va ha sol opt
  have run := chosen_greedy_forget g
  rw [shape] at run
  obtain ⟨u,strict,fin⟩ := from_high g (exactSeed t p) (exactSeed_state t p) high
  obtain ⟨a,l,b,c,eq,entry,cost⟩ := best_same_entry G vs ns va ha off run le opt
  rw [eq] at strict
  exact ⟨a,l,b,c,f,rs,u,entry,strict,fin,shape,cost⟩

theorem black_append (rs ss : List Layer) :
    BlackCapBridge.black (rs++ss)=BlackCapBridge.black rs+BlackCapBridge.black ss := by
  induction rs with
  | nil => simp [BlackCapBridge.black]
  | cons r rs ih => simp [BlackCapBridge.black,ih]; omega

def blackTotal (T:RootedTree) (W:World) :=
  (BlackCapBridge.black (Scan.rows T W.robot W.holes)).toNat

def M (T:RootedTree) (W:World) (leaf:Bool) :=
  min T.vertices.length
    (min (2*blackTotal T W+(if leaf then 0 else 4)) (H T W.holes+(if leaf then 1 else 3)))

theorem suffix_capacity {T:RootedTree} {W:World} {v:State} {pre post:List Layer} {c:Int}
    (vs:T.valid W.robot) (va:ValidHoles T.cutTree W.holes)
    (shape:pre++post=Scan.rows T W.robot W.holes)
    (g:GreedyRun v post c) :
    key v≤(T.vertices.length:Int) ∧ v.b≤(T.vertices.length:Int) := by
  have q := run_capacity_af g
  have cap := Scan.capacity_totals (A:=W.holes) vs va
  dsimp only at cap
  rw [←shape,List.map_append,Scan.Phys.sum_append,List.map_append,Scan.Phys.sum_append] at cap
  omega

theorem valid_strict {s rs c t} (g : StrictChoice s rs c t) (hs : Valid s) : Valid t := by
  induction g with
  | nil s => exact hs
  | cons legal strict tail ih => exact ih (out_valid legal)

-- Every cut of the SAME proven optimal strict choice list is within
-- both the black cap and the true-hole cap, including the actual
-- C++ ambient n clamp. Prefix and suffix costs sum to original f.
theorem optimal_cut {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    {a l b:Nat} {c f:Int} {pre post:List (Layer×Pick)} {t:State}
    (entry:Label.mk ⟨a,l,b⟩ c∈entranceLabels G W.robot W.holes)
    (g:StrictChoice ⟨a,l,b⟩ (pre++post) f t) (fin:Finished t)
    (shape:(pre++post).map Prod.fst=Scan.rows T W.robot W.holes) :
    ∃ u cp cq, StrictChoice ⟨a,l,b⟩ pre cp u ∧ StrictChoice u post cq t ∧ cp+cq=f ∧
      u.a.toNat+u.l.toNat≤M T W false ∧ u.b.toNat≤M T W false := by
  obtain ⟨u,cp,cq,p,q,eq⟩ := split g
  obtain ⟨ps,pp⟩ := trace p
  obtain ⟨qs,qq⟩ := trace q
  have shp : pre.map Prod.fst++post.map Prod.fst=Scan.rows T W.robot W.holes := by
    rw [←List.map_append,shape]
  obtain ⟨hk,hb⟩ := physical_min_cap G vs ns va ha entry pp qq shp fin
  have hC := suffix_capacity vs va shp (chosen_greedy_forget (forget q fin))
  have hV : Valid u := valid_strict p (by simp [Valid])
  have hBlack : StaticEntryBlackBridge.blackCount (pre.map Prod.fst) (post.map Prod.fst)=blackTotal T W := by
    unfold StaticEntryBlackBridge.blackCount blackTotal
    rw [←black_append,shp]
  rw [hBlack] at hk hb
  unfold Valid at hV
  unfold key at hC
  refine ⟨u,cp,cq,p,q,eq,?_,?_⟩ <;> simp [M] <;> omega

theorem optimal_leaf_cut {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true) (leaf:G.kids W.robot=[])
    {a l b:Nat} {c f:Int} {pre post:List (Layer×Pick)} {t:State}
    (entry:Label.mk ⟨a,l,b⟩ c∈entranceLabels G W.robot W.holes)
    (g:StrictChoice ⟨a,l,b⟩ (pre++post) f t) (fin:Finished t)
    (shape:(pre++post).map Prod.fst=Scan.rows T W.robot W.holes) :
    ∃ u cp cq, StrictChoice ⟨a,l,b⟩ pre cp u ∧ StrictChoice u post cq t ∧ cp+cq=f ∧
      u.a.toNat+u.l.toNat≤M T W true ∧ u.b.toNat≤M T W true := by
  obtain ⟨u,cp,cq,p,q,eq⟩ := split g
  obtain ⟨ps,pp⟩ := trace p
  obtain ⟨qs,qq⟩ := trace q
  have shp : pre.map Prod.fst++post.map Prod.fst=Scan.rows T W.robot W.holes := by
    rw [←List.map_append,shape]
  obtain ⟨hk,hb⟩ := physical_leaf_min_cap G vs ns va ha leaf entry pp qq shp fin
  have hC := suffix_capacity vs va shp (chosen_greedy_forget (forget q fin))
  have hV : Valid u := valid_strict p (by simp [Valid])
  have hBlack : StaticEntryBlackBridge.blackCount (pre.map Prod.fst) (post.map Prod.fst)=blackTotal T W := by
    unfold StaticEntryBlackBridge.blackCount blackTotal
    rw [←black_append,shp]
  rw [hBlack] at hk hb
  unfold Valid at hV
  unfold key at hC
  refine ⟨u,cp,cq,p,q,eq,?_,?_⟩ <;> simp [M] <;> omega

#print axioms best_same_entry
#print axioms optimal_witness
#print axioms suffix_capacity
#print axioms optimal_cut
#print axioms optimal_leaf_cut
end OptimalBlackCap

