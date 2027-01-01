import AFSourceSitePlan
namespace P2775Temporal.AFBridge

def CostRange (lo hi : Int) (fs : List Label) :=
  ∀ v∈fs,lo≤v.c ∧ v.c≤hi

theorem station_fee_range (v : Label) (z y : Int) (p:(z,y)∈stationPairs) :
    v.c≤stationFee v z y ∧ stationFee v z y≤v.c+4 := by
  obtain ⟨hz,yl,yh⟩:=station_pair_valid z y p
  unfold stationFee
  split <;> omega

theorem debt_base_range (v : Label) (z y h0 : Int) (p:(z,y)∈stationPairs)
    (J holes tasks : Nat) (c : CurveRecord) (e:stationDebtOne v h0 z y J holes tasks=some c) :
    v.c≤c.base ∧ c.base≤v.c+4 := by
  have q:=station_fee_range v z y p
  unfold stationDebtOne at e
  dsimp only at e
  split at e
  · simp at e
    rw [←e]
    change v.c≤stationFee v z y-2*(if z=1 ∧ min v.v.a (1+z)<2 then 1 else 0) ∧
      stationFee v z y-2*(if z=1 ∧ min v.v.a (1+z)<2 then 1 else 0)≤v.c+4
    by_cases b:z=1 ∧ min v.v.a (1+z)<2
    · simp [b,stationFee,b.1];split <;> omega
    · simpa [b] using q
  · simp at e

theorem extra_base_range (v : Label) (z y h0 : Int) (p:(z,y)∈stationPairs)
    (J tasks : Nat) (c : CurveRecord) (e:stationExtraOne v h0 z y J tasks=some c) :
    v.c≤c.base ∧ c.base≤v.c+4 := by
  have q:=station_fee_range v z y p
  unfold stationExtraOne at e
  dsimp only at e
  split at e
  · simp at e
    rw [←e]
    dsimp only
    by_cases b:z=1 ∧ (if stationInc v z=1 then 1 else min v.v.a (1+z))<2
    · simp [b,stationFee,b.1];split <;> omega
    · simpa [b] using q
  · simp at e

theorem station_exact_cost (v : Label) (z y h0 m : Int) (p:(z,y)∈stationPairs)
    (J holes tasks n P : Nat) (pref : Int→Int)
    (vld:Valid v.v) (band : key v.v≤(P:Int) ∨ v.v.b≤(P:Int))
    (hb:0≤h0 ∧ h0≤1) (hn:holes≤n) (tn:tasks≤n)
    (pc:∀ q,0≤q→q≤(J:Int)→0≤pref q ∧ pref q≤(n:Int)*J)
    (u : Label) (e:stationExactOne v h0 z y m J holes tasks pref=some u) :
    v.c≤u.c ∧ u.c≤v.c+4+(n:Int)*J+2*n := by
  have h:=station_exact_one_good v h0 z y m J holes tasks n P pref vld band hb p tn hn u e
  have f:=station_fee_range v z y p
  unfold stationExactOne at e
  by_cases ok:m<0 ∨ (J:Int)<m
  · simp [ok] at e
  · rw [if_neg ok] at e
    let N:=1+z
    let L:=stationL v z y
    let x:=min v.v.a (N-(if z=1 ∧ m≠0 ∧ v.v.b<h0+m then 1 else 0))
    let B:=v.v.b+N-x-h0-m
    let A:=v.v.a-x+z*v.v.l+max 0 (-B)
    let debt:=max B 0
    let cost:=stationFee v z y+pref m-2*(if z=1 ∧ m≠0 ∧ x<2 then 1 else 0)+A+L+debt
    change (if A+L≤(tasks:Int) ∧ debt≤(holes:Int) then some (Label.mk ⟨A,L,debt⟩ cost) else none)=some u at e
    split at e
    · simp only [Option.some.injEq] at e
      rw [←e] at h ⊢
      obtain ⟨valid,kcap,bcap,_⟩:=h
      have pr:=pc m (by omega) (by omega)
      change 0≤A ∧ 0≤L ∧ 0≤debt at valid
      change A+L≤(n:Int) at kcap
      change debt≤(n:Int) at bcap
      change v.c≤cost ∧ cost≤v.c+4+(n:Int)*J+2*n
      unfold cost
      by_cases h:z=1 ∧ m≠0 ∧ x<2
      · rw [if_pos h]
        have c3:stationFee v z y≥v.c+3 := by
          unfold stationFee
          rw [h.1]
          split <;> omega
        omega
      · rw [if_neg h]
        omega
    · simp at e

#print axioms station_fee_range
#print axioms debt_base_range
#print axioms extra_base_range
#print axioms station_exact_cost

theorem debt_curves_cost {fs : List Label} (h0 : Int) (J holes tasks : Nat)
    (lo hi : Int) (cap:CostRange lo hi fs) :
    ∀ c∈stationDebtCurves fs h0 J holes tasks,lo≤c.base ∧ c.base≤hi+4 := by
  intro c cm
  obtain ⟨v,vm,rm⟩:=List.mem_flatMap.mp cm
  obtain ⟨⟨z,y⟩,pm,e⟩:=List.mem_filterMap.mp rm
  have q:=debt_base_range v z y h0 pm J holes tasks c e
  have b:=cap v vm
  omega

theorem extra_curves_cost {fs : List Label} (h0 : Int) (J tasks : Nat)
    (lo hi : Int) (cap:CostRange lo hi fs) :
    ∀ c∈stationExtraCurves fs h0 J tasks,lo≤c.base ∧ c.base≤hi+4 := by
  intro c cm
  obtain ⟨v,vm,rm⟩:=List.mem_flatMap.mp cm
  obtain ⟨⟨z,y⟩,pm,e⟩:=List.mem_filterMap.mp rm
  have q:=extra_base_range v z y h0 pm J tasks c e
  have b:=cap v vm
  omega

theorem station_raw_cost_bound (fs : List Label) (h0 : Int) (J holes tasks n P : Nat)
    (pref : Int→Int) (sel : SelectorRule)
    (all : inputCap n P fs) (hb : 0≤h0 ∧ h0≤1) (tn:tasks≤n) (hn:holes≤n)
    (lo hi : Int) (cap:CostRange lo hi fs)
    (pc:∀ q,0≤q→q≤(J:Int)→0≤pref q ∧ pref q≤(n:Int)*J) :
    CostRange lo (hi+4+(n:Int)*J+2*n) (stationRaw fs h0 J holes tasks pref sel) := by
  have vd:=debt_input_facts fs h0 J holes tasks n P all hb tn
  have ve:=extra_input_facts fs h0 J tasks n P all hb tn
  have dc:curveCap n (stationDebtCurves fs h0 J holes tasks):=fun c m=>⟨(vd c m).1,(vd c m).2.1⟩
  have ec:curveCap n (stationExtraCurves fs h0 J tasks):=fun c m=>⟨(ve c m).1,(ve c m).2.1⟩
  intro u um
  have g:=station_raw_good fs h0 J holes tasks n P pref sel all hb tn hn u um
  unfold stationRaw at um
  simp only [List.mem_append] at um
  rcases um with (dm|dm)|em
  · unfold stationDirectLabels at dm
    obtain ⟨v,vm,rm⟩:=List.mem_flatMap.mp dm
    obtain ⟨⟨z,y⟩,pm,om⟩:=List.mem_flatMap.mp rm
    obtain ⟨m,mm,eq⟩:=List.mem_filterMap.mp om
    have q:=station_exact_cost v z y h0 m pm J holes tasks n P pref (all.1 v vm) (all.2.2 v vm)
      hb hn tn pc u eq
    have b:=cap v vm
    omega
  · obtain ⟨p,pm,rfl⟩:=List.mem_map.mp dm
    obtain ⟨r,rm,src,eq,low,high,feas,feas',_⟩:=batch_pick_facts n .debt holes tasks J _ dc sel p pm
    have q:=debt_curves_cost h0 J holes tasks lo hi cap p.curve src
    have pr:=pc (p.row-p.curve.shift) (by change 1≤p.row-p.curve.shift at feas;omega) (by exact feas')
    have a:=g.1
    have k:=g.2.1
    have b:=g.2.2.1
    change p.curve.priority+(p.curve.fixed-p.curve.priority)≤(n:Int) at k
    change -p.row≤(n:Int) at b
    change -(holes:Int)≤p.row at low
    change p.row≤0 at high
    change lo≤p.curve.base+pref (p.row-p.curve.shift)+p.curve.fixed-p.row ∧ _
    change _ ∧ p.curve.base+pref (p.row-p.curve.shift)+p.curve.fixed-p.row≤hi+4+(n:Int)*J+2*n
    omega
  · obtain ⟨p,pm,rfl⟩:=List.mem_map.mp em
    obtain ⟨r,rm,src,eq,low,high,feas,feas',_⟩:=batch_pick_facts n .extra holes tasks J _ ec sel p pm
    have q:=extra_curves_cost h0 J tasks lo hi cap p.curve src
    have pr:=pc (p.row-p.curve.shift) (by change 1≤p.row-p.curve.shift at feas;omega) (by exact feas')
    have a:=g.1
    have k:=g.2.1
    change p.row+p.curve.priority+-p.curve.priority≤(n:Int) at k
    change (r.first.fixed:Int)+2≤p.row at low
    change lo≤p.curve.base+pref (p.row-p.curve.shift)+p.row ∧ p.curve.base+pref (p.row-p.curve.shift)+p.row≤hi+4+(n:Int)*J+2*n
    omega

theorem station_after_cost_bound (fs : List Label) (h0 : Int) (J holes tasks n P : Nat)
    (pref : Int→Int) (sel : SelectorRule)
    (all : inputCap n P fs) (hb : 0≤h0 ∧ h0≤1) (tn:tasks≤n) (hn:holes≤n)
    (lo hi : Int) (cap:CostRange lo hi fs)
    (pc:∀ q,0≤q→q≤(J:Int)→0≤pref q ∧ pref q≤(n:Int)*J) :
    CostRange lo (hi+4+(n:Int)*J+2*n) (stationAfter fs h0 J holes tasks pref sel) := by
  have q:=station_raw_cost_bound fs h0 J holes tasks n P pref sel all hb tn hn lo hi cap pc
  intro v vm
  exact q v (compress_sound vm)

#print axioms debt_curves_cost
#print axioms extra_curves_cost
#print axioms station_raw_cost_bound
#print axioms station_after_cost_bound

open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan

def trueStationPrefix (L : AFSourceLayout.Layout) (i : Nat) (m : Int) :=
  sourceDepth L.units i m.toNat

theorem station_prefix_range {T : RootedTree} {s : Nat} {A : Holes}
    (L : AFSourceLayout.Layout) (eq:L.rows=rows T s A) (i : Nat) (hi:i<L.units.length)
    (m : Int) (ml:0≤m) (mh:m≤(L.units[i].station.side.length:Int)) :
    0≤trueStationPrefix L i m ∧ trueStationPrefix L i m≤
      (T.vertices.length:Int)*L.units[i].station.side.length := by
  have len:=source_side_length L.units i hi
  have caps:∀ d∈sourceSide L.units i,d≤T.vertices.length := by
    intro d dm
    have e: d∈L.units[i].station.side := by
      have p:=List.mergeSort_perm ((L.units[i]?.map fun u=>u.station.side).getD []) (fun a b:Nat=>decide (a≤b))
      have z:=p.mem_iff.mp dm
      simpa [List.getElem?_eq_getElem hi] using z
    have rm:=source_unit_row_mem L L.units[i] (List.getElem_mem hi)
    rw [eq] at rm
    exact source_row_depth_bound L.units[i].station rm d e
  have s (xs : List Nat) (c:∀ d∈xs,d≤T.vertices.length) : xs.sum≤T.vertices.length*xs.length := by
    induction xs with
    | nil=>simp
    | cons d ds ih=>
      have e:=c d (by simp)
      have q:=ih (fun d m=>c d (by simp [m]))
      simp [Nat.mul_add];omega
  have b:=s ((sourceSide L.units i).take m.toNat) (fun d dm=>caps d (List.mem_of_mem_take dm))
  have bd:((sourceSide L.units i).take m.toNat).length≤L.units[i].station.side.length := by
    rw [List.length_take,len];omega
  have q:=Nat.le_trans b (Nat.mul_le_mul_left _ bd)
  unfold trueStationPrefix sourceDepth
  exact ⟨by omega,Int.ofNat_le.mpr q⟩

theorem corridor_direct_cost (fs : List Label) (r H holes tasks : Nat) (fee : Label→Int)
    (lo hi B : Int) (cost:∀ v∈fs,lo≤fee v ∧ fee v≤hi)
    (triangle:∀ y:Nat,y≤r→(y*(y+1)/2:Nat)≤B) :
    CostRange lo (hi+B) (corridorDirect fs r H holes tasks fee) := by
  intro u um
  obtain ⟨v,vm,eq⟩:=List.mem_flatMap.mp um
  have c:=cost v vm
  unfold corridorDirectOne at eq
  dsimp only at eq
  split at eq
  · obtain ⟨y,ym,ye⟩:=List.mem_filterMap.mp eq
    have yp:y≤r := by
      have e:=List.mem_range.mp ym
      omega
    split at ye
    · simp at ye
      rw [←ye]
      have a:=triangle y yp
      dsimp only
      omega
    · simp at ye
  · simp at eq

theorem corridor_raw_cost_bound (fs : List Label) (r H holes tasks n P : Nat)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule)
    (all : inputCap n P fs) (hr:H≤r) (tn:tasks≤n) (hn:holes≤n)
    (lo hi B : Int) (cost:∀ v∈fs,lo≤fee v ∧ fee v≤hi)
    (triangle:∀ y:Nat,y≤r→(y*(y+1)/2:Nat)≤B)
    (pc:∀ q,0≤q→q≤(r:Int)→0≤pref q ∧ pref q≤B) :
    CostRange lo (hi+B) (corridorRaw fs r H holes tasks fee pref sel) := by
  have e:=release_curves_facts fs r H holes tasks n P fee all hr hn tn
  have cc:curveCap n (releaseCurves fs r H holes tasks fee):=fun c m=>⟨(e c m).1,(e c m).2.1⟩
  intro v vm
  rcases List.mem_append.mp vm with m|m
  · exact corridor_direct_cost fs r H holes tasks fee lo hi B cost triangle v m
  · obtain ⟨p,pm,rfl⟩:=List.mem_map.mp m
    obtain ⟨rr,rm,src,eq,low,high,feas,feas',_⟩:=batch_pick_facts n .release holes tasks r _ cc sel p pm
    obtain ⟨u,um,ue⟩:=List.mem_filterMap.mp src
    have baseCost:p.curve.base=fee u := by
      unfold releaseCurveOne at ue
      dsimp only at ue
      split at ue
      · simp at ue;rw [←ue]
      · simp at ue
    have q:=cost u um
    have a:0≤p.row-p.curve.shift := by
      change max 0 ((rr.first.tag:Int)-5)≤p.row-p.curve.shift at feas
      omega
    have b:p.row-p.curve.shift≤(r:Int):=feas'
    have c:=pc (p.row-p.curve.shift) a b
    change lo≤p.curve.base+pref (p.row-p.curve.shift) ∧ p.curve.base+pref (p.row-p.curve.shift)≤hi+B
    rw [baseCost]
    omega

theorem corridor_after_cost_bound (fs : List Label) (r H holes tasks n P : Nat)
    (fee : Label→Int) (pref : Int→Int) (sel : SelectorRule)
    (all : inputCap n P fs) (hr:H≤r) (tn:tasks≤n) (hn:holes≤n)
    (lo hi B : Int) (cost:∀ v∈fs,lo≤fee v ∧ fee v≤hi)
    (triangle:∀ y:Nat,y≤r→(y*(y+1)/2:Nat)≤B)
    (pc:∀ q,0≤q→q≤(r:Int)→0≤pref q ∧ pref q≤B) :
    CostRange lo (hi+B) (corridorAfter fs r H holes tasks fee pref sel) := by
  have e:=corridor_raw_cost_bound fs r H holes tasks n P fee pref sel all hr tn hn lo hi B cost triangle pc
  intro v vm
  exact e v (compress_sound vm)

#print axioms station_prefix_range
#print axioms corridor_direct_cost
#print axioms corridor_raw_cost_bound
#print axioms corridor_after_cost_bound

end P2775Temporal.AFBridge