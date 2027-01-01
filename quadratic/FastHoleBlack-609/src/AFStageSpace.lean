import AFStationSpace
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

-- Actual lists before and after station, input[k] buckets copied at most once,
-- all curves and a duplicate radix buffer (4 words each), and corridor
-- choices bounded by one per station output state.
def stageWorkspace {T:RootedTree} (L:AFSourceLayout.Layout) (e:StageEvent) : Nat :=
  let a:=sourceSite T.vertices.length L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index
  4*(2*e.kept.length+e.out.length+(exactSiteStation a e.kept).length)+
  8*((siteDebt a e.kept).length+(siteExtra a e.kept).length+
      (siteRelease a e.kept (exactOrdinaryRule a.pref)).length)

theorem source_stage_workspace_bound {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L):
    stageWorkspace (T:=T) L e≤936*(T.vertices.length+1)*(T.vertices.length+1) := by
  let n:=T.vertices.length
  let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index
  have h:=source_station_intermediate_space G vs ns va ha nmax L eq e em
  have k:=source_event_space G vs ns va ha nmax L eq e em
  have c:(siteRelease a e.kept (exactOrdinaryRule a.pref)).length≤(exactSiteStation a e.kept).length:=by
    unfold siteRelease
    split
    · simp
    · exact release_curve_count _ _ _ _ _ _
  change (exactSiteStation a e.kept).length≤9*(n+1)*(n+1)∧
    (siteDebt a e.kept).length+(siteExtra a e.kept).length≤90*(n+1)*(n+1) at h
  change e.kept.length≤9*(n+1)*(n+1)∧e.out.length≤9*(n+1)*(n+1) at k
  unfold stageWorkspace
  change 4*(2*e.kept.length+e.out.length+(exactSiteStation a e.kept).length)+
    8*((siteDebt a e.kept).length+(siteExtra a e.kept).length+(siteRelease a e.kept (exactOrdinaryRule a.pref)).length)≤936*(n+1)*(n+1)
  have b:=h.1
  have d:=h.2
  have u:=k.1
  have v:=k.2
  rw [Nat.mul_assoc] at b d u v ⊢
  omega

#print axioms source_stage_workspace_bound
end P2775Temporal.AFBridge

