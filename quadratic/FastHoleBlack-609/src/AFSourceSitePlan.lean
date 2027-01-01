import AFSourceSlice
namespace P2775Temporal.AFBridge

open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan
open AFZeroSmall (LayerUnit layerRows)

def sourceUnitAt (L : AFSourceLayout.Layout) (i : Nat) : LayerUnit :=
  L.units[i]?.getD ⟨L.terminal,[]⟩
def midRemaining (L : AFSourceLayout.Layout) (i : Nat) :=
  (sourceUnitAt L i).corridor++sourceRemaining L.units L.terminal (i+1)
def sourceSite (n : Nat) (L : AFSourceLayout.Layout)
    (pref : Nat→Int→Int) (fee : Nat→Label→Int) (tri : Nat→Int→Int) (i : Nat) : SiteArgs :=
  let u:=sourceUnitAt L i
  let mid:=midRemaining L i
  let tail:=sourceRemaining L.units L.terminal (i+1)
  ⟨(siteWidths n (layoutSchedule n L) (layoutWins L)).getD i 0,u.station.side.length,u.corridor.length,
    u.corridor.countP Layer.realHole,(u.station.realHole.toNat:Int),
    (mid.map holes).sum,(mid.map targets).sum,(tail.map holes).sum,(tail.map targets).sum,
    pref i,fee i,tri i⟩

def sourceSites (n : Nat) (L : AFSourceLayout.Layout)
    (pref : Nat→Int→Int) (fee : Nat→Label→Int) (tri : Nat→Int→Int) :=
  (List.range L.units.length).map (sourceSite n L pref fee tri)

theorem source_unit_at (L : AFSourceLayout.Layout) (i : Nat) (hi:i<L.units.length) :
    sourceUnitAt L i=L.units[i] := by simp [sourceUnitAt,List.getElem?_eq_getElem hi]

theorem source_remaining_step (us : List LayerUnit) (term : Layer) (i : Nat) (hi:i<us.length) :
    sourceRemaining us term i=us[i].rows++sourceRemaining us term (i+1) := by
  unfold sourceRemaining
  rw [List.drop_eq_getElem_cons hi]
  change (us[i].rows++layerRows (us.drop (i+1)))++[term]=_
  rw [List.append_assoc]

theorem source_mid_sublist (L : AFSourceLayout.Layout) (i : Nat) (hi:i<L.units.length) :
    (midRemaining L i).Sublist L.rows := by
  have e:=source_remaining_sublist L 0 i
  simp only [List.drop_zero] at e
  rw [source_remaining_step L.units L.terminal i hi] at e
  have z:(midRemaining L i).Sublist (L.units[i].rows++sourceRemaining L.units L.terminal (i+1)) := by
    unfold midRemaining
    rw [source_unit_at L i hi]
    exact List.Sublist.cons _ (List.Sublist.refl _)
  exact z.trans e

theorem source_site_good {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (pref : Nat→Int→Int) (fee : Nat→Label→Int) (tri : Nat→Int→Int) (i : Nat) (hi:i<L.units.length) :
    (sourceSite T.vertices.length L pref fee tri i).good T.vertices.length := by
  have cap:=Scan.capacity_totals (A:=A) vs va
  dsimp only at cap
  have mid:=source_mid_sublist L i hi
  rw [eq] at mid
  have a:=sublist_nat_sum (mid.map holes)
  have b:=sublist_nat_sum (mid.map targets)
  have z:=source_slice_caps vs va L eq 0 0 (i+1)
  simp only [sourceSlice,List.drop_zero] at z
  have white:(sourceUnitAt L i).station.realHole.toNat≤1 := by cases (sourceUnitAt L i).station.realHole <;> simp
  have H:((sourceUnitAt L i).corridor.countP Layer.realHole)≤(sourceUnitAt L i).corridor.length :=
    List.countP_le_length
  unfold sourceSite SiteArgs.good
  dsimp only
  refine ⟨by omega,by omega,H,by omega,by omega,?_,?_⟩
  · exact Int.ofNat_le.mp z.1
  · exact Int.ofNat_le.mp z.2

theorem source_site_width (n : Nat) (L : AFSourceLayout.Layout)
    (pref : Nat→Int→Int) (fee : Nat→Label→Int) (tri : Nat→Int→Int) (i : Nat) (hi:i<L.units.length) :
    (sourceSite n L pref fee tri i).P=(siteWidths n (layoutSchedule n L) (layoutWins L))[i]'(by
      simp [siteWidths,List.length_zipWith,layout_schedule_length,layoutWins,window_length];exact hi) := by
  have bound:i<(siteWidths n (layoutSchedule n L) (layoutWins L)).length := by
    simp [siteWidths,List.length_zipWith,layout_schedule_length,layoutWins,window_length];exact hi
  simp [sourceSite,List.getD,List.getElem?_eq_getElem bound]

theorem source_site_mass (n : Nat) (L : AFSourceLayout.Layout)
    (pref : Nat→Int→Int) (fee : Nat→Label→Int) (tri : Nat→Int→Int) (i : Nat) (hi:i<L.units.length) :
    (sourceSite n L pref fee tri i).J+(sourceSite n L pref fee tri i).r≤((layoutSchedule n L)[i]'(by rwa [layout_schedule_length])).w := by
  obtain ⟨u,um,w,_,_⟩:=layout_schedule_fields n L i hi
  have h:i<(layoutSchedule n L).length:=by rwa [layout_schedule_length]
  have id:(layoutSchedule n L)[i]'h=u := Option.some.inj ((List.getElem?_eq_getElem h).symm.trans um)
  rw [id,w]
  simp [sourceSite,source_unit_at L i hi,LayerUnit.weight,LayerUnit.rows]
  omega

theorem layout_source_plan {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (pref : Nat→Int→Int) (fee : Nat→Label→Int) (tri : Nat→Int→Int) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let len:wins.length=xs.length:=by simp [wins,xs,layoutWins,window_length,layout_schedule_length]
    SitePlan n xs wins len 0 (sourceSites n L pref fee tri) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  have len:wins.length=xs.length:=by simp [wins,xs,layoutWins,window_length,layout_schedule_length]
  have e (i fuel : Nat) (cap:i+fuel≤L.units.length) :
      SitePlan n xs wins len i ((List.range' i fuel).map (sourceSite n L pref fee tri)) := by
    induction fuel generalizing i with
    | zero=>exact SitePlan.nil _
    | succ fuel ih=>
      have hi:i<L.units.length:=by omega
      have j:i<xs.length:=by rw [layout_schedule_length];exact hi
      rw [List.range'_succ,List.map_cons]
      exact SitePlan.cons j (source_site_width n L pref fee tri i hi) (source_site_good vs va L eq pref fee tri i hi)
        (source_site_mass n L pref fee tri i hi) (ih (i+1) (by omega))
  simpa [sourceSites,List.range_eq_range'] using e 0 L.units.length (by omega)

#print axioms source_unit_at
#print axioms source_remaining_step
#print axioms source_mid_sublist
#print axioms source_site_good
#print axioms source_site_width
#print axioms source_site_mass
#print axioms layout_source_plan

def sourceLeadHoles (L : AFSourceLayout.Layout) :=
  ((sourceRemaining L.units L.terminal 0).map holes).sum
def sourceLeadTasks (L : AFSourceLayout.Layout) :=
  ((sourceRemaining L.units L.terminal 0).map targets).sum

theorem source_lead_bounds {T : RootedTree} {s : Nat} {A : Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) :
    L.leading.countP Layer.realHole≤L.leading.length ∧
    sourceLeadHoles L≤T.vertices.length ∧ sourceLeadTasks L≤T.vertices.length := by
  have e:=source_slice_caps vs va L eq 0 0 0
  change (sourceLeadHoles L:Int)≤(T.vertices.length:Int) ∧
    (sourceLeadTasks L:Int)≤(T.vertices.length:Int) at e
  exact ⟨List.countP_le_length,by omega,by omega⟩

open P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local

set_option maxHeartbeats 1800000 in
theorem full_charge_original_geometry (G : Scan.Adj T) {s : Nat} {A : Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true) (nmax:T.vertices.length≤1000)
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A)
    (pref : Nat→Int→Int) (fee : Nat→Label→Int) (tri : Nat→Int→Int)
    (leadFee : Label→Int) (leadPref : Int→Int)
    (matrix : CurveRun→BatchGroup→Audit.Matrix) (priority : CurveRun→Round2.Priority)
    (word:let n:=T.vertices.length
      let xs:=layoutSchedule n L
      let wins:=layoutWins L
      let sel:=fullSelectorRule matrix priority
      let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
      let f:=initialAfter (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole)
          (sourceLeadHoles L) (sourceLeadTasks L) leadFee leadPref sel
      ∀ p∈runCausal n xs wins sel geometry 0 (sourceSites n L pref fee tri) f [],
      ∀ v∈p.1.kept,Bridge.Word v.c) :
    let n:=T.vertices.length
    let xs:=layoutSchedule n L
    let wins:=layoutWins L
    let sel:=fullSelectorRule matrix priority
    let geometry:=fun t=>geometryFromSlice t (layoutSlice L t)
    let f:=initialAfter (wholeFastLabels G s A) L.leading.length (L.leading.countP Layer.realHole)
          (sourceLeadHoles L) (sourceLeadTasks L) leadFee leadPref sel
    let events:=(runCausal n xs wins sel geometry 0 (sourceSites n L pref fee tri) f []).map Prod.fst
    let cs:=geometryCalls n xs events geometry
    let input:=(events.map fun e=>e.kept.length).sum
    let rows:=(events.map fun e=>e.groups.rowBill).sum+9*(n+1)*(n+1)
    let init:=(wholeFastLabels G s A).length
    let ord:=makeOrdinaryLedger n input rows init
    entranceFullCharge G s A+mainCharge n xs wins ord (cs.flatMap TicketCall.calls)≤50000000*(n+3)*(n+3) := by
  let n:=T.vertices.length
  let xs:=layoutSchedule n L
  let wins:=layoutWins L
  have ⟨len,mass,th,ulen,win,pos,actual⟩:=layout_schedule_real_bounds vs va L eq
  have p:=layout_source_plan vs va L eq pref fee tri
  have hb:=source_lead_bounds vs va L eq
  exact full_charge_canonical_parking G vs ns va ha n rfl xs wins len mass th ulen win pos actual
    (sourceSites n L pref fee tri) p L.leading.length (L.leading.countP Layer.realHole)
    (sourceLeadHoles L) (sourceLeadTasks L) hb.1 hb.2.1 hb.2.2 leadFee leadPref matrix priority
    (layoutSlice L) (fun t tm=>layout_slice_geom vs va nmax L eq t tm)
    (fun t _ i _ _=>layout_slice_capacity vs va L eq t i) word

#print axioms source_lead_bounds
#print axioms full_charge_original_geometry

end P2775Temporal.AFBridge