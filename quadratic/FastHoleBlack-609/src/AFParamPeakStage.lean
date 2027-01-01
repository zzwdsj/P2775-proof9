import AFParamPeakOrdinary
import AFParamPeakWrites
namespace AFParamPeakStage
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan P2775Tree P2775Concrete P2775Staged
variable {T:RootedTree}
open AFParamPeakOrdinary (events site)
theorem event_sizes (G:Scan.Adj T) {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (C:Nat) (hc:C≤T.vertices.length)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈events G s A C L):
    e.kept.length≤60*(C+1)*(C+1) ∧ e.out.length≤9*(C+1)*(C+1) ∧
    (exactSiteStation (site (T:=T) C L e) e.kept).length≤9*(C+1)*(C+1):=by
  let N:=T.vertices.length
  let xs:=layoutSchedule N L
  let wins:=layoutWins L
  let geom:=AFParameterGeometry.geometry C L
  let fs:=AFParameterStart.init G s A C L
  let a:=site (T:=T) C L e
  have v:=AFParameterExecution.parameter_source_valid G vs ns va ha nmax C hc L eq
  have ev:=v.2.2 e em
  have hi:=AFParamEvents.event_index G s A C L e em
  have arg:=AFParameterGeometry.site_good vs va L eq C e.index hi
  have fields:=AFParamEvents.event_fields G vs ns va ha nmax L eq C hc e em
  have b:=exact_site_after_good C a e.kept arg fields.1
  have st:=site_station_good C a e.kept (exactOrdinaryRule a.pref) arg fields.1
  have stcap:trimCap C (exactSiteStation a e.kept):=fun u um=>⟨st.2.1 u um,(st.2.2.1 u um).1,(st.2.2.1 u um).2⟩
  have outCap:=directory_cells_bound C (exactSiteAfter a e.kept) b.1 b.2
  have oe:e.out=exactSiteAfter a e.kept:=fields.2
  rw [←oe] at outCap
  refine ⟨?_,outCap,directory_cells_bound C _ st.1 stcap⟩
  by_cases z:e.index=0
  · have a0:=exact_zero_kept C xs wins geom (AFParameterGeometry.sites N C L) fs [] v.1 e em z
    exact Nat.le_trans a0.1 v.2.1
  · have cap:=directory_cells_bound C e.kept (ev.2.2.2.2 (by omega)).1 ev.1
    rw [Nat.mul_assoc] at cap ⊢
    omega

def workspace {T:RootedTree} (C:Nat) (L:AFSourceLayout.Layout) (e:StageEvent):Nat:=
  let a:=site (T:=T) C L e
  4*(2*e.kept.length+e.out.length+(exactSiteStation a e.kept).length)+
  8*((siteDebt a e.kept).length+(siteExtra a e.kept).length+
      (siteRelease a e.kept (exactOrdinaryRule a.pref)).length)

theorem workspace_bound (G:Scan.Adj T) {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (C:Nat) (hc:C≤T.vertices.length)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (e:StageEvent) (em:e∈events G s A C L):
    workspace (T:=T) C L e≤5600*((C+1)*(C+1)):=by
  let a:=site (T:=T) C L e
  have b:=event_sizes G vs ns va ha nmax C hc L eq e em
  have c:=station_curve_count e.kept a.h0 a.J a.midHoles a.midTasks
  change (siteDebt a e.kept).length+(siteExtra a e.kept).length≤10*e.kept.length at c
  have r:(siteRelease a e.kept (exactOrdinaryRule a.pref)).length≤(exactSiteStation a e.kept).length:=by
    unfold siteRelease
    split
    · simp
    · exact release_curve_count _ _ _ _ _ _
  obtain ⟨h,out,st⟩:=b
  change (exactSiteStation a e.kept).length≤9*(C+1)*(C+1) at st
  rw [Nat.mul_assoc] at h out st
  unfold workspace
  change 4*(2*e.kept.length+e.out.length+(exactSiteStation a e.kept).length)+
    8*((siteDebt a e.kept).length+(siteExtra a e.kept).length+
      (siteRelease a e.kept (exactOrdinaryRule a.pref)).length)≤_
  omega

theorem final_size (G:Scan.Adj T) {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (nmax:T.vertices.length≤1000) (C:Nat) (hc:C≤T.vertices.length)
    (L:AFSourceLayout.Layout) (eq:L.rows=rows T s A):
    (AFParamFinal.finalLabels G s A C L).length≤60*(C+1)*(C+1)+14528*T.vertices.length*C:=by
  have w:=AFParamPeakWrites.total_writes G vs ns va ha nmax L eq C hc
  have p:(AFParamFinal.finalPair G s A C L).1.length≤60*(C+1)*(C+1):=by
    rw [(AFParamFinish.final_fields G s A C L).1]
    cases j:(AFParameterExecution.parameterEvents G s A C L).getLast? with
    | none=>simpa [j] using (AFParameterStart.init_bounds G s A C L).2.1
    | some e=>
      change e.out.length≤_
      have b:=(event_sizes G vs ns va ha nmax C hc L eq e (List.mem_of_getLast? j)).2.1
      rw [Nat.mul_assoc] at b ⊢
      omega
  have q:(readInbox (AFParamFinal.finalPair G s A C L).2 L.units.length).length≤(AFParamFinal.finalPair G s A C L).2.length:=by
    simp [readInbox,List.length_filter_le]
  unfold AFParamFinal.finalLabels
  rw [List.length_append]
  omega
#print axioms event_sizes
#print axioms workspace_bound
#print axioms final_size
end AFParamPeakStage

