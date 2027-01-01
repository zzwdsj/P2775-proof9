import AFSparseSource
import AFOrdinaryCostRange
namespace AFSparseKernel
open P2775Temporal P2775Temporal.Scan P2775Temporal.AFBridge
open AFSparse AFOrdinaryPhysical AFPhysicalCorridor
abbrev Label:=P2775Temporal.AFBridge.Label
def slope:Int:=1099511627776
theorem mk_kernel (P:Int→Int) (l u:Int) (base:Nat→Int) (m:Nat)
    (range:l≤u)
    (bound:∀ t,l≤t→t<u→-(100000000:Int)≤P (t+1)-P t∧P (t+1)-P t≤100000000)
    (inc:∀ x y,l≤x→x≤y→y<u→P (x+1)-P x≤P (y+1)-P y)
    (pv:∀ x,l≤x→x≤u→0≤P x∧P x≤100000000)
    (bv:∀ j,j<m→-(10000000000:Int)≤base j∧base j≤10000000000):
    Round2.KernelOn P l u slope∧Round2.Span P l u slope base m:=by
  refine ⟨⟨range,by decide,?_,inc⟩,⟨?_⟩⟩
  · intro t h1 h2
    have b:=bound t h1 h2
    unfold slope
    omega
  · intro j k hj hk a b al au bl bu
    have v:=pv a al au
    have w:=pv b bl bu
    have x:=bv j hj
    have y:=bv k hk
    unfold slope
    omega

theorem pref_step (r:Layer) (x:Int) (hx:0≤x∧x<r.side.length):
    prefixFee r (x+1)-prefixFee r x=(r.side[x.toNat]'(by omega):Int):=by
  have hn:x.toNat<r.side.length:=by omega
  have e:=List.getElem?_eq_getElem (l:=r.side) (i:=x.toNat) hn
  have cast:(x+1).toNat=x.toNat+1:=by omega
  unfold prefixFee
  rw [cast]
  simp only [List.take_succ,e,Option.toList_some,List.sum_cons,List.sum_nil,Nat.add_zero,Int.natCast_add]
  have e':(r.side.take x.toNat++[r.side[x.toNat]]).sum=(r.side.take x.toNat).sum+r.side[x.toNat]:=by
    induction (r.side.take x.toNat) with
    | nil=>simp
    | cons a xs ih=>simp [ih,Nat.add_assoc]
  rw [e']
  omega

theorem sum_cap (xs:List Nat) (b:Nat) (h:∀ x∈xs,x≤b):xs.sum≤xs.length*b:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hrest:=ih (fun y hy=>h y (by simp [hy]))
    simp [Nat.succ_mul]
    omega

theorem pref_values (r:Layer) (hn:r.side.length≤1000) (hd:∀ x∈r.side,x≤1000)
    (x:Int):0≤prefixFee r x∧prefixFee r x≤1000000:=by
  have e:=sum_cap (r.side.take x.toNat) 1000 (fun y h=>hd y (List.mem_of_mem_take h))
  have hlen:(r.side.take x.toNat).length≤1000:=Nat.le_trans (List.Sublist.length_le (List.take_sublist ..)) hn
  unfold prefixFee
  omega

theorem station_kernel (r:Layer) (q:CurveRun) (g:BatchGroup)
    (sort:r.side.Pairwise (·≤·)) (hn:r.side.length≤1000) (hd:∀ x∈r.side,x≤1000)
    (dom:0≤g.A∧g.A≤g.B∧g.B=r.side.length)
    (base:∀ j,j<q.items.length→-(10000000000:Int)≤(col q j).base∧(col q j).base≤10000000000):
    RowKernel (prefixFee r) slope q g:=by
  have p:=mk_kernel (prefixFee r) g.A g.B (fun j=>(col q j).base) q.items.length dom.2.1
    (by
      intro t h1 h2
      have ht:0≤t∧t<r.side.length:=by omega
      rw [pref_step r t ht]
      have b:=hd _ (List.getElem_mem (show t.toNat<r.side.length by omega))
      omega)
    (by
      intro x y xl xy yu
      have hx:0≤x∧x<r.side.length:=by omega
      have hy:0≤y∧y<r.side.length:=by omega
      rw [pref_step r x hx,pref_step r y hy]
      let i:=x.toNat
      let j:=y.toNat
      by_cases eq:i=j
      · simp [i,j] at eq
        simp [eq]
      · have ij:i<j:=by unfold i j at *;omega
        have e:=List.pairwise_iff_getElem.mp sort i j (by unfold i;omega) (by unfold j;omega) ij
        exact_mod_cast e)
    (by intro x _ _;have h:=pref_values r hn hd x;omega) base
  exact ⟨p.1,p.2⟩

theorem tri_step (x:Int) : AFPhysicalCorridor.tri (x+1)-AFPhysicalCorridor.tri x=x+1:=by
  unfold AFPhysicalCorridor.tri
  have eq:(x+1)*(x+1+1) = x*(x+1)+2*(x+1):=by
    simp [Int.add_mul,Int.mul_add]
    omega
  rw [eq]
  omega
theorem tri_values (x:Int) (hx:0≤x∧x≤1000):0≤AFPhysicalCorridor.tri x∧AFPhysicalCorridor.tri x≤1000000:=by
  unfold AFPhysicalCorridor.tri
  have a:0≤x*(x+1):=Int.mul_nonneg hx.1 (by omega)
  have b:=Int.mul_le_mul_of_nonneg_left (show x+1≤1001 by omega) hx.1
  omega

theorem release_kernel (q:CurveRun) (g:BatchGroup)
    (dom:0≤g.A∧g.A≤g.B∧g.B≤1000)
    (base:∀ j,j<q.items.length→-(10000000000:Int)≤(col q j).base∧(col q j).base≤10000000000):
    RowKernel tri slope q g:=by
  have p:=mk_kernel tri g.A g.B (fun j=>(col q j).base) q.items.length dom.2.1
    (by intro t h1 h2;rw [tri_step];omega)
    (by intro x y xl xy yu;rw [tri_step,tri_step];omega)
    (by intro x h1 h2;have h:=tri_values x (by omega);omega) base
  exact ⟨p.1,p.2⟩
#print axioms station_kernel
#print axioms release_kernel
open AFSparseSource
theorem station_kernels_source (r:Layer) (fs:List Label) (holes tasks:Nat)
    (sort:r.side.Pairwise (·≤·)) (hn:r.side.length≤1000) (hd:∀ x∈r.side,x≤1000)
    (cap:CostRange 0 1000000000 fs):
    StationKernels r fs holes tasks slope:=by
  constructor
  · intro q qm
    have first:=run_item_source _ q qm q.first (by simp [CurveRun.items])
    obtain ⟨v,vm,z,y,pair,h⟩:=debt_source_witness fs r.realHole.toNat r.side.length holes tasks q.first first
    have J:7<r.side.length:=by
      unfold stationDebtOne at h
      dsimp only at h
      split at h
      · rename_i cond
        exact cond.1
      · contradiction
    apply station_kernel r q _ sort hn hd
    · simp [makeBatchGroup]
      omega
    · intro j hj
      have e:=debt_curves_cost r.realHole.toNat r.side.length holes tasks 0 1000000000 cap _
        (run_item_source _ q qm _ (col_mem q j))
      omega
  · intro q qm
    have first:=run_item_source _ q qm q.first (by simp [CurveRun.items])
    obtain ⟨v,vm,z,y,pair,h⟩:=extra_source_witness fs r.realHole.toNat r.side.length tasks q.first first
    have J:7<r.side.length:=by
      unfold stationExtraOne at h
      dsimp only at h
      split at h
      · rename_i cond
        exact cond.1
      · contradiction
    apply station_kernel r q _ sort hn hd
    · simp [makeBatchGroup]
      omega
    · intro j hj
      have e:=extra_curves_cost r.realHole.toNat r.side.length tasks 0 1000000000 cap _
        (run_item_source _ q qm _ (col_mem q j))
      omega

theorem release_kernels_source (rs:List Layer) (fs:List Label) (holes tasks:Nat)
    (n:rs.length≤1000) (valid:∀ v∈fs,Valid v.v)
    (cap:∀ v∈fs,0≤chainFee rs v∧chainFee rs v≤2000000000):
    ∀ q∈actualRuns (releaseCurves fs rs.length (H rs) holes tasks (chainFee rs)),
      RowKernel AFPhysicalCorridor.tri slope q (makeBatchGroup .release holes tasks rs.length q):=by
  intro q qm
  have first:=run_item_source _ q qm q.first (by simp [CurveRun.items])
  obtain ⟨v,vm,he⟩:=List.mem_filterMap.mp first
  apply release_kernel
  · unfold releaseCurveOne at he
    dsimp only at he
    split at he
    · rename_i cond
      have e:=Option.some.inj he
      change 0≤max 0 ((q.first.tag:Int)-5)∧max 0 ((q.first.tag:Int)-5)≤(rs.length:Int)∧(rs.length:Int)≤1000
      rw [←e]
      have h:=corridor_fields v rs.length (H rs) (valid v vm)
      have a: 0≤corridorA v rs.length (H rs):=h.2.2.2.1
      dsimp only
      split <;> omega
    · contradiction
  · intro j hj
    have e:=run_item_source _ q qm _ (col_mem q j)
    obtain ⟨v,vm,h⟩:=List.mem_filterMap.mp e
    have bc:=cap v vm
    unfold releaseCurveOne at h
    dsimp only at h
    split at h
    · have eq:=Option.some.inj h
      rw [←eq]
      exact ⟨by change -10000000000≤chainFee rs v;omega,by change chainFee rs v≤10000000000;omega⟩
    · contradiction
#print axioms station_kernels_source
#print axioms release_kernels_source
end AFSparseKernel
