import AFSelectorSpace
namespace P2775Temporal.AFBridge
open P2775Temporal P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged

theorem source_station_intermediate_space {T:RootedTree} {s:Nat} {A:Holes}
    (G:Scan.Adj T) (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈exactSourceEvents G s A L):
    let n:=T.vertices.length
    let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index
    (exactSiteStation a e.kept).length≤9*(n+1)*(n+1) ∧
      (stationDebtCurves e.kept a.h0 a.J a.midHoles a.midTasks).length+
      (stationExtraCurves e.kept a.h0 a.J a.midTasks).length≤90*(n+1)*(n+1) := by
  let n:=T.vertices.length
  let a:=sourceSite n L (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index
  have hi:=(exact_source_event_site G s A L e em).1
  have arg:=source_site_good vs va L eq (trueStationPrefix L) (trueSiteFee L) trueTriangle e.index hi
  have ctx:=source_event_ordinary G vs ns va ha nmax L eq e em
  have st:=site_station_good n a e.kept (exactOrdinaryRule a.pref) arg ctx.1.all
  have h:trimCap n (exactSiteStation a e.kept):=fun u um=>⟨st.2.1 u um,(st.2.2.1 u um).1,(st.2.2.1 u um).2⟩
  have d:=directory_cells_bound n (exactSiteStation a e.kept) st.1 h
  have c:=station_curve_count e.kept a.h0 a.J a.midHoles a.midTasks
  have size:=(source_event_space G vs ns va ha nmax L eq e em).1
  change e.kept.length≤9*(n+1)*(n+1) at size
  rw [Nat.mul_assoc] at size
  refine ⟨d,?_⟩
  change (stationDebtCurves e.kept a.h0 a.J a.midHoles a.midTasks).length+(stationExtraCurves e.kept a.h0 a.J a.midTasks).length≤90*(n+1)*(n+1)
  rw [Nat.mul_assoc]
  omega

#print axioms source_station_intermediate_space
end P2775Temporal.AFBridge

