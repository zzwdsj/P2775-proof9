import OptimalStrictChoice
namespace OptimalInitStrict
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open TeachingOptFilter OptimalStrictChoice Pay

-- The only ArithmeticOffer/actual InitOffer discrepancy is an unchanged
-- first probe. The existing omit_need_same proof changes the first state,
-- so applying it directly to a strict witness would be unsound.
-- Instead an unchanged probe strictly costs two extra steps and cannot
-- occur in any globally optimal completed plan.
theorem optimal_init {T:RootedTree} {W:World} (G:Scan.Adj T)
    {t:EntryState} {p B:Nat} {n:Int}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (off:ArithmeticOffer T W.robot W.holes t p)
    (run:GreedyRun (initial t) (Scan.rows T W.robot W.holes) n)
    (le:(p:Int)+n+T.dep W.robot≤B) (opt:Opt T W B) :
    InitOffer G W.robot W.holes t p := by
  have cod := (code_offer_iff vs ns va ha).mpr off
  rcases cod with d|⟨y,h,m,g,base,r,z,ar,ok,hb,fit,ca,cl,eq⟩
  · exact Or.inl d
  · rcases ordinary_input_or_unchanged_probe G vs ns ar with mem|⟨eh,em,eg,fork,vy,cy,lo,eb⟩
    · exact Or.inr ⟨_,mem,r,z,rfl,hb,ok,fit,ca,cl,eq⟩
    · exfalso
      subst h m g base
      let tt := EntryState.mk t.a t.l (-(payFront r z:Int)) false
      have hz : z≠NONE→1<1 := fun q=>(ok.2.1 q).1
      let v := forkDepths T W.holes y W.robot 1 (volume T W.holes (limb T W.robot y))
        (volume T W.holes (siblings T W.robot y))
      have adm := (code_admissible v 1 r z t.a t.l (by decide) hz).mpr ⟨fit,ca,cl⟩
      obtain ⟨off',cmp⟩ := unchanged_probe_offer vy fork cy lo ok adm
      let base' := adjustPrice T W.holes W.robot y (volume T W.holes (limb T W.robot y))
        (volume T W.holes (siblings T W.robot y))+2
      let p' := entryPrice v 1 base' r z t.a t.l
      have feeOld := code_fork_fee ar vs ns va ha ok adm
      have pp : p'+2=p := by
        dsimp [p',base',v] at *
        omega
      have eqt : t=⟨t.a,t.l,-(payFront r z:Int),t.need⟩ := by cases t; simp_all
      have g' : GreedyRun (initial ⟨t.a,t.l,-(payFront r z:Int),t.need⟩) (Scan.rows T W.robot W.holes) n := by
        rw [←eqt]
        exact run
      obtain ⟨m,ml,mr⟩ := omit_need_same g'
      have npos := greedy_nonnegative run
      have mpos := greedy_nonnegative mr
      have hB : 2≤B := by omega
      have alt : AFBudget T W (B-1) := by
        refine ⟨tt,p',m.toNat,off',⟨m,by omega,mr⟩,?_⟩
        omega
      have solved : SolvesWithin T W (B-1) :=
        (solves_af_iff vs va ha _).mpr (.inr ⟨ns,alt⟩)
      have o := opt _ solved
      omega

#print axioms optimal_init
end OptimalInitStrict

