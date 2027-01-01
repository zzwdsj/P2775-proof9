import AFScheduleEndpoints
namespace P2775Temporal.AFBridge

open P2775Temporal.Scan
open AFZeroSmall (LayerUnit)
open P2775Temporal P2775Tree P2775Concrete P2775Staged

theorem station_prefix_step (L : AFSourceLayout.Layout) (i : Nat) (x : Int)
    (hx:0≤x) (hi:x<((sourceSide L.units i).length:Int)) :
    trueStationPrefix L i (x+1)-trueStationPrefix L i x =
      ((sourceSide L.units i)[x.toNat]'(by omega):Int) := by
  have z:=source_depth_delta (term:=L.terminal) (R:=L.units.length) L.units i x.toNat (by omega)
  change sourceDepth L.units i (x.toNat+1)-sourceDepth L.units i x.toNat= _ at z
  unfold trueStationPrefix
  rw [show (x+1).toNat=x.toNat+1 by omega]
  exact z

theorem station_kernel_on {T : RootedTree} {s : Nat} {A : Holes}
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ncap:T.vertices.length≤1000)
    (i:Nat) (hi:i<L.units.length) (lo:Int) (ll:0≤lo)
    (ul:lo≤(L.units[i].station.side.length:Int)) :
    Round2.KernelOn (trueStationPrefix L i) lo (L.units[i].station.side.length:Int) 1099511627776 := by
  have len:=source_side_length L.units i hi
  have caps:∀ d∈sourceSide L.units i,d≤T.vertices.length := by
    intro d dm
    have pm:=List.mergeSort_perm ((L.units[i]?.map fun u=>u.station.side).getD []) (fun a b:Nat=>decide (a≤b))
    have m:=pm.mem_iff.mp dm
    have e:d∈L.units[i].station.side:=by simpa [List.getElem?_eq_getElem hi] using m
    have rm:=source_unit_row_mem L L.units[i] (List.getElem_mem hi)
    rw [eq] at rm
    exact source_row_depth_bound L.units[i].station rm d e
  refine ⟨ul,by decide,?_,?_⟩
  · intro x a b
    have xn:x<((sourceSide L.units i).length:Int):=by rw [len];exact b
    rw [station_prefix_step L i x (by omega) xn]
    have c:=caps _ (List.getElem_mem (by omega : x.toNat<(sourceSide L.units i).length))
    omega
  · intro x y a xy b
    have yn:y<((sourceSide L.units i).length:Int):=by rw [len];exact b
    have xn:x<((sourceSide L.units i).length:Int):=by omega
    rw [station_prefix_step L i x (by omega) xn,station_prefix_step L i y (by omega) yn]
    by_cases v:x=y
    · subst y;omega
    · have r:=List.pairwise_iff_getElem.mp (source_side_sorted L.units i) x.toNat y.toNat (by omega) (by omega) (by omega)
      omega

theorem triangle_step (q:Int) : (q+1)*(q+2)/2-q*(q+1)/2=q+1 := by
  have h:(q+1)*(q+2)=q*(q+1)+2*(q+1):=by
    rw [show q+2=q+ (2:Int) by rfl,Int.mul_add,Int.mul_comm (q+1) q,Int.mul_comm (q+1) 2]
  rw [h]
  omega

theorem triangle_kernel_on (r : Nat) (rmax:r≤1000) (i:Nat) (lo:Int) (ll:0≤lo) (ul:lo≤(r:Int)) :
    Round2.KernelOn (trueTriangle i) lo (r:Int) 1099511627776 := by
  refine ⟨ul,by decide,?_,?_⟩
  · intro x a b
    unfold trueTriangle
    rw [show x+1+1=x+2 by omega,triangle_step]
    omega
  · intro x y a xy b
    unfold trueTriangle
    rw [show x+1+1=x+2 by omega,show y+1+1=y+2 by omega,triangle_step,triangle_step]
    omega

#print axioms station_prefix_step
#print axioms station_kernel_on
#print axioms triangle_step
#print axioms triangle_kernel_on


theorem ordinary_matrix_extend (pref:Int→Int) (r:CurveRun) (g:BatchGroup) (i j:Nat)
    (lo:g.A≤g.B) (hj:j<r.items.length) :
    ordinaryMatrix pref r g i j=
      r.items[j].base+Round2.extend pref g.A g.B 1099511627776 (groupLow g+i-r.items[j].shift) := by
  let x:=groupLow g+i-r.items[j].shift
  let z:=max g.A (min x g.B)
  have e:Round2.clip g.A g.B x=z := by unfold Round2.clip z;omega
  have ab:((z-x).natAbs:Int)=max (z-x) (x-z):=by
    by_cases h:0≤z-x
    · rw [Int.natAbs_of_nonneg h];omega
    · have a:-(z-x)=x-z:=by omega
      have h':0≤-(z-x):=by omega
      have v:=Int.natAbs_of_nonneg h'
      simp only [Int.natAbs_neg] at v
      rw [v,a];omega
  unfold ordinaryMatrix
  rw [List.getElem?_eq_getElem hj]
  dsimp only [Option.getD_some]
  change r.items[j].base+pref z+1099511627776*((z-x).natAbs:Int)=_
  unfold Round2.extend
  rw [e,ab]
  simp only [Int.add_assoc]
  rfl

theorem ordinary_rectangle_monge (pref : Int→Int) (r : CurveRun) (g : BatchGroup)
    (k:Round2.KernelOn pref g.A g.B 1099511627776)
    (order:r.items.Pairwise (fun a b=>a.shift≤b.shift)) :
    Audit.Monge (Round2.view (ordinaryMatrix pref r g) (groupWidth g) r.items.length) := by
  let R:=groupWidth g
  let M:=r.items.length
  have mpos:0<M:=by unfold M CurveRun.items;simp
  let ix:=fun i:Nat=>min i (R-1)
  let jx:=fun j:Nat=>min j (M-1)
  have jbound:∀ j,jx j<M := by intro j;unfold jx;omega
  let x:=fun i:Nat=>groupLow g+(ix i:Int)
  let sh:=fun j=> (r.items[jx j]'(jbound j)).shift
  let b:=fun j=> (r.items[jx j]'(jbound j)).base
  have mono:∀ i j, i≤j→x i≤x j := by intro i j ij;unfold x ix;omega
  have sorted:∀ i j,i≤j→sh i≤sh j := by
    intro i j ij
    have le:jx i≤jx j:=by unfold jx;omega
    by_cases same:jx i=jx j
    · unfold sh
      have e:(r.items[jx i]'(jbound i))=(r.items[jx j]'(jbound j)) := by
        apply Option.some.inj
        rw [←List.getElem?_eq_getElem (jbound i),←List.getElem?_eq_getElem (jbound j),same]
      rw [e]
      exact Int.le_refl _
    · exact List.pairwise_iff_getElem.mp order _ _ (jbound i) (jbound j) (by omega)
  have e:=Round2.batch_monge k (x:=x) (shift:=sh) (base:=b) mono sorted
  have eq:Round2.view (ordinaryMatrix pref r g) R M=Round2.batch pref g.A g.B 1099511627776 x sh b := by
    funext i j
    change ordinaryMatrix pref r g (ix i) (jx j)=_
    rw [ordinary_matrix_extend pref r g _ _ k.range (jbound j)]
    rfl
  change Audit.Monge (Round2.view (ordinaryMatrix pref r g) R M)
  rw [eq]
  exact e

theorem ordinary_rectTM (pref : Int→Int) (r : CurveRun) (g : BatchGroup)
    (k:Round2.KernelOn pref g.A g.B 1099511627776)
    (order:r.items.Pairwise (fun a b=>a.shift≤b.shift)) :
    Round2.RectTM (ordinaryMatrix pref r g) (groupWidth g) r.items.length := by
  have m:=ordinary_rectangle_monge pref r g k order
  intro i a j l ia an jl lm h
  have e:=Audit.tm_of_monge m i a j l ia jl
  rw [Round2.view_eq (by omega : i<groupWidth g) lm,Round2.view_eq (by omega : i<groupWidth g) (by omega : j<r.items.length),
      Round2.view_eq an lm,Round2.view_eq an (by omega : j<r.items.length)] at e
  exact e h

theorem ordinary_minima_work (pref : Int→Int) (r : CurveRun) (g : BatchGroup)
    (k:Round2.KernelOn pref g.A g.B 1099511627776)
    (order:r.items.Pairwise (fun a b=>a.shift≤b.shift)) :
    let run:=Round2.minima (ordinaryMatrix pref r g) (groupWidth g) r.items.length
    2*run.cmp≤4*r.items.length+12*groupWidth g ∧ run.scans≤r.items.length+6*groupWidth g :=
  Round2.minima_linear (ordinary_rectTM pref r g k order)

#print axioms ordinary_matrix_extend
#print axioms ordinary_rectangle_monge
#print axioms ordinary_rectTM
#print axioms ordinary_minima_work


theorem station_debt_min_B (fs:List Label) (h0:Int) (J holes tasks:Nat)
    (r:CurveRun) (rm:r∈actualRuns (stationDebtCurves fs h0 J holes tasks)) : 7<J := by
  have e:=run_item_source _ r rm r.first (by simp [CurveRun.items])
  obtain ⟨v,vm,m⟩:=List.mem_flatMap.mp e
  obtain ⟨p,pm,h⟩:=List.mem_filterMap.mp m
  rcases p with ⟨z,y⟩
  unfold stationDebtOne at h
  dsimp only at h
  split at h
  · rename_i c
    exact c.1
  · contradiction

theorem station_extra_min_B (fs:List Label) (h0:Int) (J tasks:Nat)
    (r:CurveRun) (rm:r∈actualRuns (stationExtraCurves fs h0 J tasks)) : 7<J := by
  have e:=run_item_source _ r rm r.first (by simp [CurveRun.items])
  obtain ⟨v,vm,m⟩:=List.mem_flatMap.mp e
  obtain ⟨p,pm,h⟩:=List.mem_filterMap.mp m
  rcases p with ⟨z,y⟩
  unfold stationExtraOne at h
  dsimp only at h
  split at h
  · rename_i c
    exact c.1
  · contradiction

theorem release_group_A_bound (fs:List Label) (r H holes tasks:Nat) (fee:Label→Int)
    (rr:CurveRun) (rm:rr∈actualRuns (releaseCurves fs r H holes tasks fee)) :
    0≤(makeBatchGroup .release holes tasks r rr).A ∧
    (makeBatchGroup .release holes tasks r rr).A≤(r:Int) := by
  have e:=run_item_source _ rr rm rr.first (by simp [CurveRun.items])
  obtain ⟨v,vm,h⟩:=List.mem_filterMap.mp e
  unfold releaseCurveOne at h
  dsimp only at h
  split at h
  · rename_i c
    have eq:rr.first.tag=(if corridorA v r H<2 then (corridorA v r H).toNat else 5+corridorFirst v r H) :=
      congrArg CurveRecord.tag (Option.some.inj h).symm
    simp only [makeBatchGroup,if_pos rfl] 
    rw [eq]
    by_cases z:corridorA v r H<2
    · simp [z]
      omega
    · simp [z]
      have q:=c.2.2
      omega
  · contradiction

theorem actual_station_debt_rect {T : RootedTree} {s : Nat} {A : Holes}
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ncap:T.vertices.length≤1000)
    (i:Nat) (hi:i<L.units.length) (fs:List Label) (h0:Int) (holes tasks:Nat)
    (rr:CurveRun) (rm:rr∈actualRuns (stationDebtCurves fs h0 L.units[i].station.side.length holes tasks)) :
    let g:=makeBatchGroup .debt holes tasks L.units[i].station.side.length rr
    Audit.Monge (Round2.view (ordinaryMatrix (trueStationPrefix L i) rr g) (groupWidth g) rr.items.length) := by
  let J:=L.units[i].station.side.length
  let g:=makeBatchGroup .debt holes tasks J rr
  have b:=station_debt_min_B fs h0 J holes tasks rr rm
  have k:Round2.KernelOn (trueStationPrefix L i) g.A g.B 1099511627776 :=
    station_kernel_on L eq ncap i hi 1 (by decide) (by omega)
  exact ordinary_rectangle_monge _ rr g k ((actual_runs_exact _).shifts rr rm).2

theorem actual_station_extra_rect {T : RootedTree} {s : Nat} {A : Holes}
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) (ncap:T.vertices.length≤1000)
    (i:Nat) (hi:i<L.units.length) (fs:List Label) (h0:Int) (holes tasks:Nat)
    (rr:CurveRun) (rm:rr∈actualRuns (stationExtraCurves fs h0 L.units[i].station.side.length tasks)) :
    let g:=makeBatchGroup .extra holes tasks L.units[i].station.side.length rr
    Audit.Monge (Round2.view (ordinaryMatrix (trueStationPrefix L i) rr g) (groupWidth g) rr.items.length) := by
  let J:=L.units[i].station.side.length
  let g:=makeBatchGroup .extra holes tasks J rr
  have b:=station_extra_min_B fs h0 J tasks rr rm
  have k:Round2.KernelOn (trueStationPrefix L i) g.A g.B 1099511627776 :=
    station_kernel_on L eq ncap i hi 1 (by decide) (by omega)
  exact ordinary_rectangle_monge _ rr g k ((actual_runs_exact _).shifts rr rm).2

theorem actual_release_rect (fs:List Label) (r H holes tasks:Nat) (fee:Label→Int) (i:Nat)
    (rmax:r≤1000) (rr:CurveRun) (rm:rr∈actualRuns (releaseCurves fs r H holes tasks fee)) :
    let g:=makeBatchGroup .release holes tasks r rr
    Audit.Monge (Round2.view (ordinaryMatrix (trueTriangle i) rr g) (groupWidth g) rr.items.length) := by
  let g:=makeBatchGroup .release holes tasks r rr
  have b:=release_group_A_bound fs r H holes tasks fee rr rm
  have k:Round2.KernelOn (trueTriangle i) g.A g.B 1099511627776 :=
    triangle_kernel_on r rmax i g.A b.1 b.2
  exact ordinary_rectangle_monge _ rr g k ((actual_runs_exact _).shifts rr rm).2

#print axioms station_debt_min_B
#print axioms station_extra_min_B
#print axioms release_group_A_bound
#print axioms actual_station_debt_rect
#print axioms actual_station_extra_rect
#print axioms actual_release_rect

end P2775Temporal.AFBridge