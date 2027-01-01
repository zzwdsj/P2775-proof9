import AFParamReady
namespace AFParamReadyCap
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
open AFZeroSmall (beforeAt afterAt)
open AFMain AFProgress AFMainLocal AFPrice AFPricePhysical AFStageNormalize AFStageReady AFParamReady
abbrev Lab:=P2775Temporal.AFBridge.Label

theorem ready_cap {T:RootedTree} {W:World} (G:Scan.Adj T)
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes)
    (ha:W.holes W.robot=true)
    (L:AFSourceLayout.Layout) (eq:L.rows=Scan.rows T W.robot W.holes)
    (C B i:Nat) (hi:i≤L.units.length)
    (e:Entry) (hc:OptimalCappedBudget.cap G W≤C)
    (opt:TeachingOptFilter.Opt T W B) (ready:paramReady T W.robot W.holes L C B i e):
    Valid e.state ∧ key e.state≤(C:Int) ∧ e.state.b≤(C:Int):=by
  have g:=AFProgress.ready_good ready
  obtain ⟨real,n,run,bound⟩:=(site_good T W.robot W.holes L B i hi e).mp g
  have sh:=AFSourceLayout.prefix_split L (L.offset+i)
  rw [←AFSourceLayout.cut_pre,←AFSourceLayout.cut_post] at sh
  rw [AFSourceLayout.site_prefix L i hi,AFSourceLayout.site_post L i hi,eq] at sh
  have cap:=AFUniversalResult.real_entry_optimal_cap G vs ns va ha sh real run bound opt
  have v:=real_entry_valid real
  refine ⟨v,?_,?_⟩
  · unfold key
    unfold Valid at v
    omega
  · unfold Valid at v
    omega

#print axioms ready_cap
end AFParamReadyCap

