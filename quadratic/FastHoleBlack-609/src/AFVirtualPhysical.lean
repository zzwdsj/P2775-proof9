import AFSourceParking
import AFSelection
import AFPhysicalFinal
namespace AFVirtualPhysical
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace toRaw editedLayers)
open AFBoard
open AFVirtual (Edit)
open AFPrice AFPricePhysical
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

theorem rawLayers_of_edits {es:List Edit} {front:List Raw} (h:es.map toRaw=front):
    rawLayers es=front.map Raw.r := by
  rw [←h]
  simp [rawLayers,List.map_map,Function.comp_def,toRaw]

theorem first_id_not_in_late_edits {T:RootedTree} {s:Nat} {A:Holes}
    {pre post:List Layer} {es:List Edit}
    (hrows:rows T s A=pre++rawLayers es++post)
    (hne:pre≠[]):1∉ids es := by
  have h:Consecutive 1 (rows T s A):=by
    unfold Consecutive
    rw [row_indices]
    simp [rows]
  rw [hrows] at h
  cases pre with
  | nil=>contradiction
  | cons r pre=>
    change Consecutive 1 (r::(pre++rawLayers es++post)) at h
    have ht:Consecutive 2 (pre++rawLayers es++post):=(consecutive_cons.mp h).2
    unfold Consecutive at ht
    intro hm
    have hm':1∈(rawLayers es).map Layer.idx:=(ids_subset es).subset hm
    have hh:1∈(pre++rawLayers es++post).map Layer.idx:=by
      simp only [List.map_append]
      exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hm')))
    rw [ht] at hh
    have hb:=List.mem_range'_1.mp hh
    omega

-- If a virtual deletion modifies the initial board, the old full
-- physical restoration proof produces a strictly cheaper REAL answer.
-- This theorem also covers harmless edits of already-black centres:
-- such edits leave the board identical and the suffix is genuinely valid.
theorem restore_virtual_suffix {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre post:List Layer} {es:List Edit} {new:Entry} {c:Int}
    (hrows:rows T s A=pre++rawLayers es++post) (hne:pre≠[])
    (he:RealEntry T s A pre new)
    (hed:Run new.state (editedLayers es++post) c)
    (bound:new.cost+c+T.dep s≤(B:Int))
    (opt:AFGlobal.PhysicalOpt T s A B):
    Run new.state (rawLayers es++post) c := by
  let A':=restoredBoard T s A (ids es)
  have h1:=first_id_not_in_late_edits hrows hne
  have hmap:=physical_rows_partition T s A vs pre post es hrows
  by_cases heq:A'=A
  · change rows T s A'=pre++editedLayers es++post at hmap
    rw [heq,hrows] at hmap
    have hh:pre++(rawLayers es++post)=pre++(editedLayers es++post):=by simpa [List.append_assoc] using hmap
    have hh':rawLayers es++post=editedLayers es++post:=List.append_cancel_left hh
    rw [hh']
    exact hed
  · have hdiff:∃ x,A' x≠A x:=by
      classical
      by_cases h:∃ x,A' x≠A x
      · exact h
      · exfalso
        apply heq
        funext x
        by_cases hx:A' x=A x
        · exact hx
        · exact False.elim (h ⟨x,hx⟩)
    obtain ⟨x,hx⟩:=hdiff
    have hbsub:=board_subset T s A (ids es) x
    have hx':A' x=false:=by
      cases e:A' x
      · rfl
      · have hA:A x=true:=hbsub e
        exact False.elim (hx (e.trans hA.symm))
    have hxA:A x=true:=by cases h:A x <;> simp_all
    obtain ⟨t,p,qs,a,hof,hqr,hpre,hcost⟩:=he
    have hh:=AFShort.rawTrace_append_run hpre hed
    rw [hqr] at hh
    have hnon:=AFSaturation.run_cost_nonneg hh
    let f:Nat:=(a+c).toNat
    have hf:(f:Int)=a+c:=by dsimp [f];omega
    have hneg:t.b≤0:=(offer_flags hof).1
    have hrun:∃ z≤(f:Int),Run (if t.need then norm (probeSeed t) else norm t)
      (pre++editedLayers es++post) z:=by
      refine ⟨a+c,by omega,?_⟩
      cases hn:t.need <;> simpa [P2775Temporal.AFBridge.initial,hn,List.append_assoc] using hh
    obtain ⟨n,hn,hlt⟩:=AFPhysical.full_af_deleted_center_improves vs ns va ha pre post es
      hrows h1 t p f hof hneg hrun x hxA hx'
    have ho:=opt n hn
    omega

-- The actual recovered state is priced at real debt u-j. The virtual
-- comparison permits only the promised absolute supplier savings.
-- On a physical optimum, the constructed edited suffix must be a real
-- valid suffix, since every real centre deletion would contradict optimum.
theorem virtual_real_suffix {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre post window:List Layer} {front:List Raw} {old new:Entry}
    {mid:State} {cost tail:Int} (tr:RawTrace old.state front mid cost)
    (hzero:mid.b=0) (v j:Nat) (hj:j≤v) (hdebt:old.state.b=32+v)
    (hrel:AFVirtual.Rel old.state new.state j) (hstation:AFSelection.Actual.stationTotal front≤6)
    (hsorted:∀ q∈front,q.r.side.Pairwise (·≤·))
    (d:Int) (hwindow:∃ rest,window=front.map Raw.r++rest)
    (g:Run mid post tail)
    (hrows:rows T s A=pre++front.map Raw.r++post) (hne:pre≠[])
    (he:RealEntry T s A pre new)
    (hcmp:new.cost-old.cost≤ -d*j+
      AFProject.pref (AFSelection.sortInt (AFSelection.Actual.fullPriceList d window)) v-
      AFProject.pref (AFSelection.sortInt (AFSelection.Actual.fullPriceList d window)) (v-j))
    (opt:AFGlobal.PhysicalOpt T s A B) (hb:(B:Int)=old.cost+cost+tail+T.dep s):
    ∃ n,Run new.state (front.map Raw.r++post) n ∧ new.cost+n≤old.cost+cost+tail := by
  obtain ⟨es,n,hraw,hed,hsave,_⟩:=AFSelection.Actual.window_replay_with_suffix tr hzero v j hj hdebt
    hrel hstation hsorted d window hwindow post tail g
  have heq:=rawLayers_of_edits hraw
  have hrows':rows T s A=pre++rawLayers es++post:=by rwa [heq]
  rw [Int.neg_mul] at hcmp
  have hnew:new.cost+n≤old.cost+cost+tail:=by omega
  have hr:=restore_virtual_suffix vs ns va ha hrows' hne he hed (by omega) opt
  rw [heq] at hr
  exact ⟨n,hr,hnew⟩

-- A critical virtual row is actually queried: original b=LOW+v is
-- reachable with j=0 and there are enough window items before its zero.
theorem virtual_window_cap {old mid:State} {front:List Raw} {c:Int} {window:List Layer}
    (h:RawTrace old front mid c) (hz:mid.b=0) (v:Nat) (hb:old.b=32+v)
    (hs:AFSelection.Actual.stationTotal front≤6) (d:Int)
    (hw:∃ rest,window=front.map Raw.r++rest):
    v≤(AFSelection.sortInt (AFSelection.Actual.fullPriceList d window)).length := by
  have h1:=AFSelection.Actual.paid_len_to_zero h hz v hb hs d
  have h2:=(AFSelection.Actual.stream_subset d front).length_le
  obtain ⟨rest,he⟩:=hw
  have hh:(AFSelection.sortInt (AFSelection.Actual.fullPriceList d window)).length=
      (AFSelection.Actual.supplyStream d window).length:=by
    rw [(AFSelection.sortInt_perm _).length_eq]
    simp [AFSelection.Actual.fullPriceList]
  rw [he,AFSelection.Actual.supply_append,List.length_append] at hh
  rw [he]
  omega

-- AF.cpp segment virtual ask loops skip exactly these impossible ranges.
theorem virtual_request_in_range (lo hi H G W t v:Int)
    (hlo:lo≤t) (hhi:t≤hi) (hm:0≤t-H-32-v∧t-H-32-v≤G)
    (hv:1≤v∧v≤W):
    max 1 (lo-H-32-G)≤v∧v≤min W (hi-H-32) := by omega

-- Compare a true virtual row to the old legal j=0 reference. project is
-- the exact finite argmin over all j (with endpoint slope extension).
def virtualBase (R:Int) (G W:List Int) (H:Int) (v:Nat) (e:Entry):Int :=
  e.cost+(AFProject.project R G W (e.state.b-H-32) v).1
def virtualBack (R:Int) (G W:List Int) (H:Int) (v:Nat) (e:Entry):Nat :=
  (AFProject.project R G W (e.state.b-H-32) v).2

theorem virtual_old_upper (R:Int) (G W:List Int) (H:Int) (v:Nat) (e:Entry)
    (hR:0≤R) (hG:∀ z∈G,-R≤z∧z≤R) (hW:∀ z∈W,-R≤z∧z≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·))
    (hv:v≤W.length)
    (hm:0≤e.state.b-H-32-v) (hcap:e.state.b-H-32-v≤G.length):
    virtualBase R G W H v e≤e.cost+AFProject.pref G (e.state.b-H-32-v).toNat := by
  have hh:=(AFProject.project_correct R G W hR hG hW hsG hsW (e.state.b-H-32) v hv).2.2 0 (by omega)
  simp only [Nat.sub_zero] at hh
  unfold AFProject.splitCost at hh
  rw [AFProject.price_inside R G _ hm hcap,AFProject.price_inside R W _ (by omega) (by omega)] at hh
  have he:((v:Int).toNat)=v:=by omega
  rw [he] at hh
  unfold virtualBase
  omega

theorem virtual_back_valid (R:Int) (G W:List Int) (H:Int) (v:Nat) (e:Entry)
    (hR:0≤R) (hG:∀ z∈G,-R≤z∧z≤R) (hW:∀ z∈W,-R≤z∧z≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (hv:v≤W.length):
    virtualBack R G W H v e≤v :=
  (AFProject.project_correct R G W hR hG hW hsG hsW (e.state.b-H-32) v hv).1

theorem virtual_recover_score (R:Int) (G W:List Int) (H:Int) (v:Nat) (e:Entry)
    (hR:0≤R) (hG:∀ z∈G,-R≤z∧z≤R) (hW:∀ z∈W,-R≤z∧z≤R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (hv:v≤W.length)
    (hm:0≤e.state.b-H-(32+(v:Int)-(virtualBack R G W H v e:Int)))
    (hcap:e.state.b-H-(32+(v:Int)-(virtualBack R G W H v e:Int))≤G.length):
    let j:=virtualBack R G W H v e
    let b:=32+(v:Int)-(j:Int)
    let m:=e.state.b-H-b
    virtualBase R G W H v e =
      e.cost+AFProject.pref G m.toNat+AFProject.pref W (v-j)-AFProject.pref W v := by
  let j:=virtualBack R G W H v e
  have h:=AFProject.project_recover R e.state.b H 0 0 e.cost 0 G W hR hG hW hsG hsW v hv j rfl hm hcap
  have hp:=h.2.2.1
  change e.cost+(AFProject.project R G W (e.state.b-H-32) v).1=e.cost+AFProject.pref G (e.state.b-H-(32+(v:Int)-(j:Int))).toNat+AFProject.pref W (v-j)-AFProject.pref W v
  change (AFProject.project R G W (e.state.b-H-32) v).1=AFProject.pref G (e.state.b-H-(32+(v:Int)-(j:Int))).toNat+AFProject.pref W (v-j)-AFProject.pref W v at hp
  omega

theorem rank_strict_inside (R:Int) (W:List Int) (h:∀ z∈W,-R<z∧z<R) (w:Int)
    (hw:0≤w) (hcap:w<W.length):
    -R<AFProject.rank R W w∧AFProject.rank R W w<R := by
  have hi:w.toNat<W.length:=by omega
  have hval:=h W[w.toNat] (List.getElem_mem hi)
  simp [AFProject.rank,show ¬w<0 by omega,show ¬(W.length:Int)≤w by omega,List.getElem?_eq_getElem hi]
  exact hval

-- Finite large extension cannot choose an invalid mass if there exists
-- ANY legal split: move one unit back into the feasible G interval and
-- compare exact adjacent rank slopes. Strict W bounds prevent ties.
theorem project_mass_valid_if_exists (R:Int) (G W:List Int) (s:Int) (v:Nat)
    (hR:0≤R) (hG:∀ z∈G,-R≤z∧z≤R) (hW:∀ z∈W,-R<z∧z<R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (hv:v≤W.length)
    (existsValid:∃ j≤v,0≤s-(v:Int)+j∧s-(v:Int)+j≤G.length):
    let j:=(AFProject.project R G W s v).2
    0≤s-(v:Int)+j∧s-(v:Int)+j≤G.length := by
  have hW':∀ z∈W,-R≤z∧z≤R:=fun z hz=>let h:=hW z hz;⟨by omega,by omega⟩
  obtain ⟨hj,he,hmin⟩:=AFProject.project_correct R G W hR hG hW' hsG hsW s v hv
  let j:Nat:=(AFProject.project R G W s v).2
  change j≤v at hj
  change (AFProject.project R G W s v).1=AFProject.splitCost R G W s (v-j:Nat)-AFProject.pref W v at he
  change ∀ j'≤v,(AFProject.project R G W s v).1≤AFProject.splitCost R G W s (v-j':Nat)-AFProject.pref W v at hmin
  change 0≤s-(v:Int)+j∧s-(v:Int)+j≤G.length
  obtain ⟨jj,hjj,hlo,hhi⟩:=existsValid
  let w:Int:=(v:Int)-(j:Int)
  have hw:(v-j:Nat)=w.toNat:=by dsimp [w];omega
  have hcast:((v-j:Nat):Int)=w:=by dsimp [w];omega
  rw [hcast] at he
  constructor
  · by_cases h0:0≤s-(v:Int)+j
    · exact h0
    · have hjlt:j<v:=by omega
      have hwl:1≤w:=by dsimp [w];omega
      have hwcap:w-1<W.length:=by dsimp [w];omega
      have hsl:=AFProject.split_slope R G W s (w-1)
      have harg:s-(w-1)-1=s-w:=by omega
      rw [harg] at hsl
      have hneg:s-w<0:=by dsimp [w];omega
      rw [show AFProject.rank R G (s-w)= -R by simp [AFProject.rank,hneg]] at hsl
      have hwstrict:=rank_strict_inside R W hW (w-1) (by omega) hwcap
      have hm:=hmin (j+1) (by omega)
      have hcast':((v-(j+1):Nat):Int)=w-1:=by dsimp [w];omega
      rw [hcast'] at hm
      rw [show w-1+1=w by omega] at hsl
      omega
  · by_cases h0:s-(v:Int)+j≤G.length
    · exact h0
    · have hjp:0<j:=by omega
      have hwl:0≤w:=by dsimp [w];omega
      have hwcap:w<W.length:=by dsimp [w];omega
      have hsl:=AFProject.split_slope R G W s w
      have hgte:(G.length:Int)≤s-w-1:=by dsimp [w];omega
      have hnn:¬s-w-1<0:=by omega
      rw [show AFProject.rank R G (s-w-1)=R by simp [AFProject.rank,hgte,hnn]] at hsl
      have hwstrict:=rank_strict_inside R W hW w hwl hwcap
      have hm:=hmin (j-1) (by omega)
      have hcast':((v-(j-1):Nat):Int)=w+1:=by dsimp [w];omega
      rw [hcast'] at hm
      omega

-- Even when a column has no legal split, it must not win a comparison
-- against a real j=0 score if the finite extension slope exceeds every
-- real score plus the total discount and the 0..3 tier margin.
theorem invalid_project_penalty (R:Int) (G W:List Int) (s:Int) (v:Nat)
    (hR:0≤R) (hG:∀ z∈G,0≤z∧z≤R) (hW:∀ z∈W,0≤z∧z<R)
    (hsG:G.Pairwise (·≤·)) (hsW:W.Pairwise (·≤·)) (hv:v≤W.length)
    (noValid:∀ j≤v,¬(0≤s-(v:Int)+j∧s-(v:Int)+j≤G.length)):
    R-AFProject.pref W v≤(AFProject.project R G W s v).1 := by
  have hG':∀ z∈G,-R≤z∧z≤R:=fun z hz=>let h:=hG z hz;⟨by omega,by omega⟩
  have hW':∀ z∈W,-R≤z∧z≤R:=fun z hz=>let h:=hW z hz;⟨by omega,by omega⟩
  obtain ⟨hj,he,hmin⟩:=AFProject.project_correct R G W hR hG' hW' hsG hsW s v hv
  let j:Nat:=(AFProject.project R G W s v).2
  change j≤v at hj
  change (AFProject.project R G W s v).1=AFProject.splitCost R G W s (v-j:Nat)-AFProject.pref W v at he
  let w:Int:=(v:Int)-(j:Int)
  have hcast:((v-j:Nat):Int)=w:=by dsimp [w];omega
  rw [hcast] at he
  unfold AFProject.splitCost at he
  have hw:0≤w:=by dsimp [w];omega
  have hwcap:w≤W.length:=by dsimp [w];omega
  have hbad:=noValid j hj
  have hsum:∀ xs:List Int, (∀ z∈xs,0≤z)→0≤xs.sum:=by
    intro xs hh
    induction xs with
    | nil=>simp
    | cons x xs ih=>have hx:=hh x (by simp);have ht:=ih (fun y hy=>hh y (by simp [hy]));simp;omega
  have hwfee:0≤AFProject.price R W w:=by
    rw [AFProject.price_inside R W w hw hwcap]
    unfold AFProject.pref
    exact hsum _ (fun z hz=>(hW z ((List.take_sublist w.toNat W).subset hz)).1)
  by_cases hlt:s-w<0
  · rw [AFProject.price_lo R G _ (by omega)] at he
    have hmul:R≤-R*(s-w):=by
      rw [Int.neg_mul,←Int.mul_neg]
      have hm:1≤ -(s-w):=by omega
      have hh:=Int.mul_le_mul_of_nonneg_left hm hR
      simpa using hh
    omega
  · have hhi:(G.length:Int)<s-w:=by dsimp [w] at *;omega
    rw [AFProject.price_hi R G _ (by omega)] at he
    have hsumG:0≤AFProject.pref G G.length:=by
      unfold AFProject.pref
      exact hsum _ (fun z hz=>(hG z ((List.take_sublist G.length G).subset hz)).1)
    have hmul:R≤R*(s-w-G.length):=by
      have hm:1≤s-w-G.length:=by omega
      have hh:=Int.mul_le_mul_of_nonneg_left hm hR
      simpa using hh
    omega

open AFParking AFParkGreedy AFParkCoords AFSourceParking

def InputOK (k:Int) (e:Entry):Prop:=
  Valid e.state∧AFFixed.stock e.state=k∧2≤e.state.a∧e.state.a≤k-1∧0≤e.cost

theorem virtualPrefix_construct {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t)
    (hA:2≤t.a) (hl:1≤t.l) (hk:4≤AFFixed.stock t)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (AFFixed.stock t))
    (v:Nat) (hb:u.b=32+v) (R:Int) (W:List Int)
    (hR:0≤R) (hG:∀ z∈priceList 0 (xs.map Prod.fst),-R≤z∧z≤R)
    (hW:∀ z∈W,-R≤z∧z≤R) (hsW:W.Pairwise (·≤·)) (hvW:v≤W.length)
    (cost:Int) (e:Entry) (he:InputOK (AFFixed.stock t) e)
    (hm:0≤mass e (xs.map Prod.fst) (32+(v:Int)-(virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e:Int)))
    (hcap:mass e (xs.map Prod.fst) (32+(v:Int)-(virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e:Int))≤(priceList 0 (xs.map Prod.fst)).length)
    (hprice:
      let vb:=virtualBase R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e
      (t.a≤e.state.a∧vb≤rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b)∨
      vb+4≤rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b):
    ∃ ys:List (Layer×Pick),ys.map Prod.fst=xs.map Prod.fst ∧ quota ys∧
      ∃ w m,AFFixed.SatRun e.state ys w m ∧
      AFVirtual.Rel u w (virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e) ∧
      (∃ q j, (xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) q ∧
        (∀ i<q,¬(xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) i) ∧

        q≤j∧j≤q+3∧realCount S (AFFixed.stock t) e.state.a j∧
        stopCount (oldModes ys)=j∧w.a=reach S (AFFixed.stock t) e.state.a j-xs.length) ∧
      e.cost+m-(cost+c)≤ -(xs.length:Int)*(virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e:Int)+
        AFProject.pref W v-AFProject.pref W (v-virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e) := by
  let rs:=xs.map Prod.fst
  let G:=priceList 0 rs
  let H:=centerCount rs
  let k:=AFFixed.stock t
  let r₀:=stopCount (oldModes xs)
  let back:=virtualBack R G W H v e
  let b:=32+(v:Int)-(back:Int)
  let m₀:=mass e rs b
  let X:=virtualBase R G W H v e
  change 0≤m₀ at hm
  change m₀≤G.length at hcap
  change (t.a≤e.state.a∧X≤rowBase ⟨t,cost⟩ rs u.b)∨X+4≤rowBase ⟨t,cost⟩ rs u.b at hprice
  obtain ⟨hev,hek,hea,hec,hecost⟩:=he
  have hsG:=priceList_sorted 0 rs hs
  have hback:back≤v:=virtual_back_valid R G W H v e hR hG hW hsG hsW hvW
  have hbpos:0<b:=by dsimp [b];omega
  have hmcast:(m₀.toNat:Int)=m₀:=by omega
  have hmcap:m₀.toNat≤G.length:=by omega
  obtain ⟨alloc,hrows,hquota,hcount,hbase⟩:=choose_supply 0 rs m₀.toNat hs hmcap
  have hS':S.pos=stationCoords 0 alloc:=by rw [hS];exact stationCoords_rows 0 xs alloc hrows.symm
  have hlen:alloc.length=xs.length:=by have h:=congrArg List.length hrows;simpa [rs] using h
  have hnt:∀ q∈alloc,q.1.terminal=false:=by
    intro q hq
    have hr:q.1∈rs:=by rw [←hrows];exact List.mem_map.mpr ⟨q,hq,rfl⟩
    obtain ⟨rp,hrp,heq⟩:=List.mem_map.mp hr
    rw [←heq];exact sat_all_nonterminal h rp hrp
  have hmass:=total_paid_count alloc
  rw [hrows,hcount,hmcast] at hmass
  have hmeq:m₀=e.state.b-H-b:=rfl
  have hmass':AFFixed.totalPaid alloc=e.state.b-b:=by
    change AFFixed.totalPaid alloc=H+m₀ at hmass
    omega
  have hpos:AFFixed.totalPaid alloc<e.state.b:=by omega
  have hbound:=actual_greedy_bound (original_avail_plan h) S hS
  change u.a+(xs.length:Int)≤reach S k t.a r₀ at hbound
  have hcapOld:t.a≤k-1:=by dsimp [k];unfold AFFixed.stock;omega
  have hu:0≤u.a:=(sat_run_valid h hv).1
  have hmax:=reach_a_mono S k t.a (k-1) hcapOld r₀
  have hmaxfeas:(xs.length:Int)≤reach S k (k-1) r₀:=by omega
  have hend:S.last<(xs.length:Int):=by
    have h:=S.last_mem
    rw [hS] at h
    simpa using (stationCoords_bounds xs 0 S.last h).2
  obtain ⟨q,hq₀,hq,hqmin⟩:=least_exists_below (fun j=>(xs.length:Int)≤reach S k (k-1) j) r₀ hmaxfeas
  have hcand:∃ j₀,realCount S k e.state.a j₀ ∧ reach S k t.a r₀≤reach S k e.state.a j₀ ∧
      X+4*(j₀:Int)≤rowBase ⟨t,cost⟩ rs u.b+4*(r₀:Int):=by
    rcases hprice with ⟨ham,hpr⟩|hpr
    · have hm:=reach_a_mono S k t.a e.state.a ham r₀
      obtain ⟨j,hj,hreal,heq⟩:=compress_real_count S k e.state.a (by omega) r₀
      exact ⟨j,hreal,by omega,by omega⟩
    · obtain ⟨j,hj,hreal,hr⟩:=one_extra_parking S k t.a e.state.a hk hcapOld hea r₀
      exact ⟨j,hreal,hr,by omega⟩
  obtain ⟨j₀,hjreal,hjreach,hjprice⟩:=hcand
  have hjfeas:(xs.length:Int)≤reach S k e.state.a j₀:=by omega
  obtain ⟨j,hqj,hj3,hjj,hreal,hreach⟩:=four_candidates S k e.state.a xs.length hk hea hec hgap hend j₀ hjfeas q hq hqmin
  have hfeas:(alloc.length:Int)≤reach S k e.state.a j:=by rw [hlen];omega
  obtain ⟨flags,hplan,hcnt⟩:=greedy_actual_plan S k e.state.a hk hea hgap alloc hS' hnt j hreal hfeas
  have hplan':AvailPlan (AFFixed.stock e.state) e.state.a alloc flags (reach S k e.state.a j-alloc.length):=by rwa [hek]
  obtain ⟨w,m,hr,haw,hbw,hkw,hcost⟩:=construct_sat hev hquota hpos hplan'
  have hnewb:w.b=b:=by omega
  have hstock:AFFixed.stock u=k:=(AFFixed.fixed_prefix t u xs c h).1
  change AFFixed.stock w=AFFixed.stock e.state at hkw
  have hnewk:AFFixed.stock w=AFFixed.stock u:=by omega
  have hmore:u.a≤w.a:=by rw [hlen] at haw;omega
  have hvalid:=sat_run_valid hr hev
  have hrel:AFVirtual.Rel u w back:=by
    change AFFixed.stock w=AFFixed.stock u at hnewk
    unfold AFFixed.stock at hnewk
    refine ⟨sat_run_valid h hv,hvalid,hmore,by omega,?_,by omega⟩
    dsimp [b] at hnewb
    omega
  let ys:=picks alloc flags
  have hys:ys.map Prod.fst=rs:=(picks_layers hplan).trans hrows
  have hyq:quota ys:=sat_quota hr
  have holdbase:=supply_lower 0 xs (sat_quota h) hs
  change centerFee 0 rs+AFProject.pref G (sideCount xs)≤baseFee 0 xs at holdbase
  have hmassold:=old_mass_eq h cost
  change mass ⟨t,cost⟩ rs u.b=sideCount xs at hmassold
  have hmold:(mass ⟨t,cost⟩ rs u.b).toNat=sideCount xs:=by omega
  have holdcost:=sat_original_cost h
  change c=(xs.length:Int)*(k+u.b)+baseFee 0 xs+4*(r₀:Int) at holdcost
  have hnewprice:X+4*(j:Int)≤rowBase ⟨t,cost⟩ rs u.b+4*(r₀:Int):=by omega
  have hscore:=virtual_recover_score R G W H v e hR hG hW hsG hsW hvW hm hcap
  change X=e.cost+AFProject.pref G m₀.toNat+AFProject.pref W (v-back)-AFProject.pref W v at hscore
  change X+4*(j:Int)≤cost+AFProject.pref G (mass ⟨t,cost⟩ rs u.b).toNat+4*(r₀:Int) at hnewprice
  rw [hmold] at hnewprice
  change m=(alloc.length:Int)*(AFFixed.stock e.state+w.b)+baseFee 0 alloc+4*stopCount flags at hcost
  rw [hlen,hek,hnewb,hbase,hcnt] at hcost
  change m=(xs.length:Int)*(k+b)+(centerFee 0 rs+AFProject.pref G m₀.toNat)+4*(j:Int) at hcost
  have heq:b=u.b-(back:Int):=by dsimp [b];omega
  rw [heq,show k+(u.b-(back:Int))=k+u.b-(back:Int) by omega,Int.mul_sub] at hcost
  refine ⟨ys,hys,hyq,w,m,hr,hrel,⟨q,j,hq,hqmin,hqj,hj3,hreal,by rw [picks_modes hplan];exact hcnt,by simpa [hlen] using haw⟩,?_⟩
  change e.cost+m-(cost+c)≤-(xs.length:Int)*(back:Int)+AFProject.pref W v-AFProject.pref W (v-back)
  rw [Int.neg_mul]
  omega

-- A saturated block can be appended to a genuine reachable input label,
-- giving another genuine reachable label carrying its exact real cost.
theorem satTrace {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c):
    ∃ qs:List Raw,qs.map Raw.r=xs.map Prod.fst∧RawTrace t qs u c := by
  induction h with
  | nil=>exact ⟨[],rfl,.nil _⟩
  | @cons t r p xs u n g h ih=>
    obtain ⟨qs,he,hr⟩:=ih
    exact ⟨⟨r,p,greedy r t p⟩::qs,by simp [he],.cons g.legal hr⟩

theorem real_entry_append_sat {T:RootedTree} {s:Nat} {A:Holes}
    {pre:List Layer} {e:Entry} {ys:List (Layer×Pick)} {w:State} {m:Int}
    (he:RealEntry T s A pre e) (h:AFFixed.SatRun e.state ys w m):
    RealEntry T s A (pre++ys.map Prod.fst) ⟨w,e.cost+m⟩ := by
  obtain ⟨t,p,qs,c,hof,hrows,hpre,hcost⟩:=he
  obtain ⟨ps,hps,hs⟩:=satTrace h
  have hh:=AFShort.rawTrace_append hpre hs
  refine ⟨t,p,qs++ps,c+m,hof,by simp [List.map_append,hrows,hps],hh,?_⟩
  change e.cost+m=(p:Int)+(c+m)
  omega

-- Abstract local output of selectRows. This is precisely the contract of
-- audited SMAWK/Bands/priority paint: for each threshold 0..3 choose the
-- highest priority a among columns within that threshold, emitting it once
-- (duplicate witnesses allowed in the mathematical contract).
def SelectFour (E emitted:List Entry) (score:Entry→Int) : Prop :=
  ∃ emin∈E,(∀ e∈E,score emin≤score e) ∧
    ∀ δ:Nat,δ≤3→∃ e∈emitted,e∈E∧score e≤score emin+δ∧
      ∀ f∈E,score f≤score emin+δ→f.state.a≤e.state.a

theorem select_four_exchange (E emitted:List Entry) (score:Entry→Int)
    (hsel:SelectFour E emitted score) (old:Entry) (hold:old∈E) (ref:Int)
    (href:score old≤ref):
    ∃ e∈emitted,e∈E∧
      ((old.state.a≤e.state.a∧score e≤ref)∨score e+4≤ref)∧score e≤ref := by
  obtain ⟨emin,hm,hmin,hsel⟩:=hsel
  have hh:=hmin old hold
  by_cases hgap:score old<score emin+4
  · let δ:Nat:=(score old-score emin).toNat
    have heq:(δ:Int)=score old-score emin:=by dsimp [δ];omega
    have hδ:δ≤3:=by omega
    obtain ⟨e,he,heE,hcost,ha⟩:=hsel δ hδ
    have ha':old.state.a≤e.state.a:=ha old hold (by omega)
    exact ⟨e,he,heE,.inl ⟨ha',by omega⟩,by omega⟩
  · obtain ⟨e,he,heE,hcost,ha⟩:=hsel 0 (by omega)
    exact ⟨e,he,heE,.inr (by omega),by omega⟩

-- Exact interior low-debt or right-boundary row selection using the
-- *actual emitted witnesses*, rather than asserting existence of an
-- independent mathematical choice.
theorem selected_exact_row {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t) (ha:2≤t.a) (hl:1≤t.l)
    (hk:4≤AFFixed.stock t) (hb:0<u.b) (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (AFFixed.stock t))
    (cost:Int) (E emitted:List Entry) (hold:⟨t,cost⟩∈E)
    (hE:∀ e∈E,feasible e (xs.map Prod.fst) (AFFixed.stock t) u.b)
    (hsel:SelectFour E emitted (fun e=>rowBase e (xs.map Prod.fst) u.b))
    {rest:List Layer} {d:Int} (tail:Run u rest d):
    ∃ e∈emitted,e∈E∧∃ ys:List (Layer×Pick),ys.map Prod.fst=xs.map Prod.fst ∧
      ∃ w m,AFFixed.SatRun e.state ys w m∧w.b=u.b∧AFFixed.stock w=AFFixed.stock u∧u.a≤w.a∧
      (∃ q j flags, (xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) q∧
        (∀ i<q,¬(xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) i)∧
        q≤j∧j≤q+3∧realCount S (AFFixed.stock t) e.state.a j∧
        stopCount flags=j∧oldModes ys=flags∧w.a=reach S (AFFixed.stock t) e.state.a j-xs.length)∧
      (∃ n,Run e.state (xs.map Prod.fst++rest) n∧e.cost+n≤cost+c+d) := by
  obtain ⟨e,he,heE,hp,_⟩:=select_four_exchange E emitted (fun e=>rowBase e (xs.map Prod.fst) u.b)
    hsel ⟨t,cost⟩ hold (rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b) (by exact Int.le_refl _)
  obtain ⟨ys,hy,hquota,hbase,w,m,hr,hb',hk',ha',hpark,n,hfull,hcost⟩:=
    price_exchange h hv ha hl hk hb hs S hS hgap cost e (hE e heE) hp tail
  exact ⟨e,he,heE,ys,hy,w,m,hr,hb',hk',ha',hpark,n,hfull,hcost⟩

-- Select the actual reported virtual column. Invalid columns have a
-- proved finite penalty, so none of the selected tiers can be invalid
-- while the original j=0 column is feasible. Strict slope and score-
-- separation premises correspond to the machine integer SLOPE proof.
theorem selected_virtual_column {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t) (ha:2≤t.a) (hl:1≤t.l) (hk:4≤AFFixed.stock t)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (AFFixed.stock t))
    (v:Nat) (hb:u.b=32+v) (R:Int) (W:List Int)
    (hR:0≤R) (hG:∀ z∈priceList 0 (xs.map Prod.fst),0≤z∧z≤R)
    (hW:∀ z∈W,0≤z∧z<R) (hsW:W.Pairwise (·≤·)) (hvW:v≤W.length)
    (cost:Int) (E emitted:List Entry) (hold:⟨t,cost⟩∈E)
    (hE:∀ e∈E,InputOK (AFFixed.stock t) e)
    (hsel:SelectFour E emitted (virtualBase R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v))
    (penalty:rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b+AFProject.pref W v<R):
    ∃ e∈emitted,e∈E∧∃ ys:List (Layer×Pick),ys.map Prod.fst=xs.map Prod.fst∧
      ∃ w m,AFFixed.SatRun e.state ys w m∧
      AFVirtual.Rel u w (virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e)∧
      (∃ q j, (xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) q∧
        (∀ i<q,¬(xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) i)∧
        q≤j∧j≤q+3∧realCount S (AFFixed.stock t) e.state.a j∧
        stopCount (oldModes ys)=j∧w.a=reach S (AFFixed.stock t) e.state.a j-xs.length)∧
      e.cost+m-(cost+c)≤ -(xs.length:Int)*(virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e:Int)+
        AFProject.pref W v-AFProject.pref W (v-virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e) := by
  let rs:=xs.map Prod.fst
  let G:=priceList 0 rs
  let H:=centerCount rs
  let old:Entry:=⟨t,cost⟩
  let score:=virtualBase R G W H v
  let ref:=rowBase old rs u.b
  have hsG:=priceList_sorted 0 rs hs
  have hG':∀ z∈G,-R≤z∧z≤R:=fun z hz=>let h:=hG z hz;⟨by omega,by omega⟩
  have hW':∀ z∈W,-R≤z∧z≤R:=fun z hz=>let h:=hW z hz;⟨by omega,by omega⟩
  have hWs:∀ z∈W,-R<z∧z<R:=by
    intro z hz
    have hh:=hW z hz
    have hRp:0<R:=by omega
    omega
  have hmold:=old_mass_eq h cost
  have hcap:=quota_count_cap 0 xs (sat_quota h)
  change mass old rs u.b=sideCount xs at hmold
  change sideCount xs≤G.length at hcap
  have hmold':old.state.b-H-32-v=sideCount xs:=by
    unfold mass at hmold
    dsimp [H]
    omega
  have hupper:=virtual_old_upper R G W H v old hR hG' hW' hsG hsW hvW
    (by omega) (by omega)
  have hscore:score old≤ref:=by
    change virtualBase R G W H v old≤old.cost+AFProject.pref G (mass old rs u.b).toNat
    have he:old.state.b-H-32-v=mass old rs u.b:=by unfold mass;dsimp [H];omega
    rw [he] at hupper
    exact hupper
  obtain ⟨e,he,heE,hprice,heScore⟩:=select_four_exchange E emitted score hsel old hold ref hscore
  have heOK:=hE e heE
  let s₀:=e.state.b-H-32
  have heValid:∃ j≤v,0≤s₀-(v:Int)+j∧s₀-(v:Int)+j≤G.length:=by
    classical
    by_cases hh:∃ j≤v,0≤s₀-(v:Int)+j∧s₀-(v:Int)+j≤G.length
    · exact hh
    · have hn:∀ j≤v,¬(0≤s₀-(v:Int)+j∧s₀-(v:Int)+j≤G.length):=by
        intro j hj hk
        exact hh ⟨j,hj,hk⟩
      have hpen:=invalid_project_penalty R G W s₀ v hR hG hW hsG hsW hvW hn
      change R-AFProject.pref W v≤(AFProject.project R G W (e.state.b-H-32) v).1 at hpen
      change e.cost+(AFProject.project R G W (e.state.b-H-32) v).1≤ref at heScore
      change ref+AFProject.pref W v<R at penalty
      have hecost:=heOK.2.2.2.2
      omega
  have hvalid:=project_mass_valid_if_exists R G W s₀ v hR hG' hWs hsG hsW hvW heValid
  let j:=virtualBack R G W H v e
  change 0≤s₀-(v:Int)+j∧s₀-(v:Int)+j≤G.length at hvalid
  have hm:mass e rs (32+(v:Int)-(j:Int))=s₀-(v:Int)+j:=by unfold mass;dsimp [s₀,H];omega
  have hmass:0≤mass e rs (32+(v:Int)-(j:Int)):=by rw [hm];exact hvalid.1
  have hmasscap:mass e rs (32+(v:Int)-(j:Int))≤G.length:=by rw [hm];exact hvalid.2
  obtain ⟨ys,hy,hquota,w,m,hr,hrel,hpark,hcost⟩:=virtualPrefix_construct h hv ha hl hk hs S hS hgap v hb R W
    hR hG' hW' hsW hvW cost e heOK hmass hmasscap hprice
  exact ⟨e,he,heE,ys,hy,w,m,hr,hrel,hpark,hcost⟩

end AFVirtualPhysical
#print axioms AFVirtualPhysical.rawLayers_of_edits
#print axioms AFVirtualPhysical.first_id_not_in_late_edits
#print axioms AFVirtualPhysical.restore_virtual_suffix
#print axioms AFVirtualPhysical.virtual_real_suffix

#print axioms AFVirtualPhysical.virtual_window_cap
#print axioms AFVirtualPhysical.virtual_request_in_range
#print axioms AFVirtualPhysical.virtual_old_upper
#print axioms AFVirtualPhysical.virtual_back_valid
#print axioms AFVirtualPhysical.virtual_recover_score
#print axioms AFVirtualPhysical.rank_strict_inside
#print axioms AFVirtualPhysical.project_mass_valid_if_exists
#print axioms AFVirtualPhysical.invalid_project_penalty
#print axioms AFVirtualPhysical.virtualPrefix_construct

#print axioms AFVirtualPhysical.satTrace
#print axioms AFVirtualPhysical.real_entry_append_sat
#print axioms AFVirtualPhysical.select_four_exchange
#print axioms AFVirtualPhysical.selected_exact_row
#print axioms AFVirtualPhysical.selected_virtual_column
