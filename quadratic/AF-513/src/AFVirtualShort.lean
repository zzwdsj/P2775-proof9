import AFMainLocal
namespace AFVirtualShort
open AFVirtualPhysical
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace toRaw editedLayers)
open AFBoard AFPrice AFPricePhysical
open AFVirtual (Edit)
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

theorem restore_virtual_layers {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre post:List Layer} {es:List Edit} {new:Entry} {c:Int}
    (hrows:rows T s A=pre++rawLayers es++post) (hne:pre≠[])
    (he:RealEntry T s A pre new)
    (hed:Run new.state (editedLayers es++post) c)
    (bound:new.cost+c+T.dep s≤(B:Int))
    (opt:AFGlobal.PhysicalOpt T s A B):
    editedLayers es=rawLayers es := by
  let A':=restoredBoard T s A (ids es)
  have h1:=first_id_not_in_late_edits hrows hne
  have hmap:=physical_rows_partition T s A vs pre post es hrows
  by_cases heq:A'=A
  · change rows T s A'=pre++editedLayers es++post at hmap
    rw [heq,hrows] at hmap
    have hh:pre++(rawLayers es++post)=pre++(editedLayers es++post):=by simpa [List.append_assoc] using hmap
    have hh':rawLayers es++post=editedLayers es++post:=List.append_cancel_left hh
    exact (List.append_cancel_right hh').symm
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


theorem edited_raw_trace {t w:State} {es:List Edit} {c:Int}
    (h:AFVirtual.Edited t es w c):
    ∃ qs,qs.map Raw.r=editedLayers es ∧ RawTrace t qs w c:=by
  induction h with
  | nil t=>exact ⟨[],rfl,.nil _⟩
  | @cons t e es u m he ht ih=>
    obtain ⟨qs,hq,htrace⟩:=ih
    let q:Raw:=⟨AFVirtual.editLayer e.r e.keep,AFVirtual.editPick e.p e.m, e.x⟩
    exact ⟨q::qs,by simp [q,editedLayers,hq],.cons he htrace⟩

theorem virtual_real_short_suffix {T:RootedTree} {s B:Nat} {A:Holes}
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
    ∃ qs w z n,qs.map Raw.r=front.map Raw.r ∧ RawTrace new.state qs w z ∧ w.b=0 ∧
      Run w post n ∧ new.cost+z+n≤old.cost+cost+tail := by
  obtain ⟨es,w,c',hraw,hed,hrel',hr,hsave⟩:=AFSelection.Actual.window_selection_replay
    tr hzero v j hj hdebt hrel hstation hsorted d window hwindow
  obtain ⟨n,hn,hg⟩:=greedy_complete g hrel'.2.1 (AFSelection.Actual.replay_dom hrel')
  have hrun:=AFSelection.Actual.edited_append_run hed (greedy_sound hg)
  have heq:=rawLayers_of_edits hraw
  have hrows':rows T s A=pre++rawLayers es++post:=by rwa [heq]
  rw [Int.neg_mul] at hcmp
  have hnew:new.cost+c'+n≤old.cost+cost+tail:=by omega
  have hsame:=restore_virtual_layers vs ns va ha hrows' hne he hrun (by omega) opt
  obtain ⟨qs,hqs,htr⟩:=edited_raw_trace hed
  rw [hsame,heq] at hqs
  have hz:w.b=0:=by
    have h:=hrel'.2.2.2.2.1
    omega
  exact ⟨qs,w,c',n,hqs,htr,hz,greedy_sound hg,hnew⟩

#print axioms restore_virtual_layers
#print axioms edited_raw_trace
#print axioms virtual_real_short_suffix
open AFParking AFParkGreedy AFParkCoords AFSourceParking
theorem selected_virtual_short_handoff {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre post window:List Layer} {front:List Raw} {t u mid:State}
    {xs:List (Layer×Pick)} {c cost tailCost tail:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t) (hA:2≤t.a) (hl:1≤t.l) (hk:4≤AFFixed.stock t)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (AFFixed.stock t))
    (hne:xs≠[]) (v:Nat) (hb:u.b=32+v) (R:Int)
    (hR:0≤R) (hG:∀ z∈priceList 0 (xs.map Prod.fst),0≤z∧z≤R)
    (hW:∀ z∈AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window),0≤z∧z<R)
    (E emitted:List Entry) (hold:⟨t,cost⟩∈E)
    (hE:∀ e∈E,InputOK (AFFixed.stock t) e)
    (hReal:∀ e∈E,RealEntry T s A pre e)
    (hsel:SelectFour E emitted (virtualBase R (priceList 0 (xs.map Prod.fst))
        (AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window)) (centerCount (xs.map Prod.fst)) v))
    (penalty:rowBase ⟨t,cost⟩ (xs.map Prod.fst) u.b+
      AFProject.pref (AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window)) v<R)
    (tr:RawTrace u front mid tailCost) (hz:mid.b=0)
    (hstation:AFSelection.Actual.stationTotal front≤6)
    (hws:∀ q∈front,q.r.side.Pairwise (·≤·))
    (hw:∃ rest,window=front.map Raw.r++rest) (g:Run mid post tail)
    (hrows:rows T s A=(pre++xs.map Prod.fst)++front.map Raw.r++post)
    (opt:AFGlobal.PhysicalOpt T s A B) (hB:(B:Int)=cost+c+tailCost+tail+T.dep s):
    ∃ e∈emitted,e∈E∧
      ∃ ys:List (Layer×Pick),ys.map Prod.fst=xs.map Prod.fst∧
      ∃ w m,AFFixed.SatRun e.state ys w m∧
        RealEntry T s A (pre++xs.map Prod.fst) ⟨w,e.cost+m⟩∧
        AFVirtual.Rel u w (virtualBack R (priceList 0 (xs.map Prod.fst))
          (AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window)) (centerCount (xs.map Prod.fst)) v e)∧
        (∃ q j, (xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) q∧
          (∀ i<q,¬(xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) i)∧
          q≤j∧j≤q+3∧realCount S (AFFixed.stock t) e.state.a j∧
          stopCount (oldModes ys)=j∧w.a=reach S (AFFixed.stock t) e.state.a j-xs.length)∧
        ∃ qs w' z n,qs.map Raw.r=front.map Raw.r ∧ RawTrace w qs w' z ∧ w'.b=0 ∧
          Run w' post n ∧ (e.cost+m+z+n+(T.dep s:Int))≤B := by
  let W:=AFSelection.sortInt (AFSelection.Actual.fullPriceList xs.length window)
  have hvW:v≤W.length:=virtual_window_cap tr hz v hb hstation xs.length hw
  have hsW:W.Pairwise (·≤·):=AFSelection.sortInt_sorted _
  obtain ⟨e,he,heE,ys,hy,w,m,hr,hrel,hpark,hcost⟩:=selected_virtual_column h hv hA hl hk hs S hS hgap
    v hb R W hR hG hW hsW hvW cost E emitted hold hE hsel penalty
  have hreal:=real_entry_append_sat (hReal e heE) hr
  rw [hy] at hreal
  let old:Entry:=⟨u,cost+c⟩
  let new:Entry:=⟨w,e.cost+m⟩
  let j:=virtualBack R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e
  have hG':∀ z∈priceList 0 (xs.map Prod.fst),-R≤z∧z≤R:=fun z hz=>let h:=hG z hz;⟨by omega,by omega⟩
  have hW':∀ z∈W,-R≤z∧z≤R:=fun z hz=>let h:=hW z hz;⟨by omega,by omega⟩
  have hj:j≤v:=virtual_back_valid R (priceList 0 (xs.map Prod.fst)) W (centerCount (xs.map Prod.fst)) v e hR hG' hW' (priceList_sorted 0 _ hs) hsW hvW
  have hpre:pre++xs.map Prod.fst≠[]:=by
    intro h
    have hl:=congrArg List.length h
    simp at hl
    exact hne hl.2
  change new.cost-old.cost≤ -(xs.length:Int)*(j:Int)+AFProject.pref W v-AFProject.pref W (v-j) at hcost
  obtain ⟨qs,w',z,n,hq,hrw,hz',hn,hcost'⟩:=virtual_real_short_suffix vs ns va ha (old:=old) (new:=new) tr hz v j hj hb hrel
    hstation hws xs.length hw g hrows hpre hreal hcost opt (by dsimp [old];omega)
  exact ⟨e,he,heE,ys,hy,w,m,hr,hreal,hrel,hpark,qs,w',z,n,hq,hrw,hz',hn,by dsimp [new,old] at hcost';omega⟩



#print axioms selected_virtual_short_handoff

-- Debt remaining before a genuine zero in the six-unit window fits the
-- exact code's ordinary keep band. The six protected direct matches are
-- charged separately; the result is stronger than LOW+window.size().
theorem debt_fits_window {t w:State} {qs:List Raw} {c:Int} {window:List Layer}
    (h:RawTrace t qs w c) (hz:w.b=0)
    (hs:AFSelection.Actual.stationTotal qs≤6) (d:Int)
    (hw:∃ rest,window=qs.map Raw.r++rest):
    t.b≤32+(AFSelection.Actual.fullPriceList d window).length:=by
  have hpay:=AFSelection.Actual.raw_debt_payment h
  have hraw:=AFSelection.Actual.raw_ok h
  have hp:=AFSelection.Actual.pay_total d qs hraw
  have hpr:=AFSelection.Actual.protectedTotal_bound qs hraw
  have hsub:=(AFSelection.Actual.stream_subset d qs).length_le
  obtain ⟨rest,eq⟩:=hw
  have len:(AFSelection.Actual.fullPriceList d window).length=
      (AFSelection.Actual.supplyStream d window).length:=by simp [AFSelection.Actual.fullPriceList]
  rw [eq,AFSelection.Actual.supply_append,List.length_append] at len
  rw [eq]
  omega
#print axioms debt_fits_window

-- Strengthened continuation dominance: any legal finite prefix can be
-- copied greedily while keeping the final debt no larger. This is what
-- makes a zero-ending witness survive later directory/trim replacements.
theorem trace_dom_greedy {u v w:State} {qs:List Raw} {c:Int}
    (h:RawTrace v qs w c) (hu:Valid u) (dom:Dom u v):
    ∃ ps z m,ps.map Raw.r=qs.map Raw.r ∧ RawTrace u ps z m ∧
      AFShort.allGreedy u ps ∧ Dom z w ∧ m≤c := by
  induction h generalizing u with
  | nil=>exact ⟨[],u,0,rfl,.nil _,by simp [AFShort.allGreedy],dom,by omega⟩
  | @cons v q qs w n legal tail ih=>
    have copy:=legal_copy legal hu
    have glegal:=greedy_legal copy
    have gd:=dom_trans (greedy_dom copy) (dom_copy legal hu dom)
    have cc:=dom_cut (dom_copy legal hu dom)
    have ff:=fee_mono (r:=q.r) (p:=q.p) (x:=min u.a q.x) (y:=q.x)
        (by simp only [Int.min_def];split <;> omega)
    have cg:=greedy_step_cost copy
    obtain ⟨ps,z,m,he,hr,hg,hd,hm⟩:=ih (out_valid glegal) gd
    let q':Raw:=⟨q.r,q.p,greedy q.r u q.p⟩
    have trace:=RawTrace.cons (q:=q') glegal hr
    refine ⟨q'::ps,z,_,by simp [q',he],trace,?_,hd,?_⟩
    · exact ⟨rfl,hg⟩
    · change (fee q.r q.p (greedy q.r u q.p):Int)+cut (out q.r u q.p (greedy q.r u q.p))+m
        ≤(fee q.r q.p q.x:Int)+cut (out q.r v q.p q.x)+n
      change cut (out q.r u q.p (min u.a q.x))≤cut (out q.r v q.p q.x) at cc
      change (fee q.r q.p (greedy q.r u q.p):Int)+cut (out q.r u q.p (greedy q.r u q.p))≤(fee q.r q.p (min u.a q.x):Int)+cut (out q.r u q.p (min u.a q.x)) at cg
      omega

theorem trace_dom_zero {u v w:State} {qs:List Raw} {c:Int}
    (h:RawTrace v qs w c) (hu:Valid u) (dom:Dom u v) (hz:w.b=0):
    ∃ ps z m,ps.map Raw.r=qs.map Raw.r ∧ RawTrace u ps z m ∧ z.b=0∧
      AFShort.allGreedy u ps∧Dom z w∧m≤c:=by
  obtain ⟨ps,z,m,he,hr,hg,hd,hm⟩:=trace_dom_greedy h hu dom
  have hv:=AFMainLocal.raw_valid hr hu
  exact ⟨ps,z,m,he,hr,by have :=hd.1;have :=hv.2.2;omega,hg,hd,hm⟩

#print axioms trace_dom_greedy
#print axioms trace_dom_zero

-- Middle residue bucket replacement contributes at most four in its
-- first station and then has a debt/lock dominating original successor.
-- This strengthens AFNine.middle_replace by exposing the local witness.
theorem middle_first_dom {u v:State} {r:Layer} {p:Pick}
    (hu:Valid u) (hm:Middle u) (hv:Middle v) (hk:key u=key v)
    (hb:u.b=v.b) (hs:P2775Temporal.AFBridge.Station r)
    (legal:LegalAF r v p (greedy r v p)):
    ∃ q,LegalAF r u q (greedy r u q) ∧
       Dom (out r u q (greedy r u q)) (out r v p (greedy r v p)) ∧
       (fee r q (greedy r u q):Int)+cut (out r u q (greedy r u q))
         ≤(fee r p (greedy r v p):Int)+cut (out r v p (greedy r v p))+4 := by
  have ub := hu.2.2
  have va := hm.1
  have wa := hv.1
  have vl := hv.2
  have bit := legal.bit
  have y := legal.release
  have gx : greedy r v p= (if p.stop=1 ∧ p.m>0 ∧ v.b<(r.realHole.toNat:Int)+p.m then 1 else 1+(p.stop:Int)) := by
    unfold greedy
    simp only [Int.min_def]
    repeat' first | omega | split
  by_cases st:p.stop=1
  · have gx' : greedy r u p=greedy r v p := by
      rw [gx]
      unfold greedy
      simp only [Int.min_def]
      repeat' first | omega | split
    have lu := greedy_legal (legal_copy legal hu)
    have eo : out r u p (greedy r u p)=out r v p (greedy r v p) := by
      rw [gx']
      simp [out,P2775Temporal.AFBridge.out,balance,st,hb,key] at hk ⊢
      omega
    refine ⟨p,lu,?_,?_⟩
    · rw [eo];simp [Dom]
    · rw [eo,gx'];omega
  · have zero : p.stop=0 := by omega
    have xx : greedy r v p=1 := by simp [gx,zero]
    let q:=addStop p
    have lq : LegalAF r u q 2 := by
      have cap := legal.capacity
      have give := legal.give
      have s := hs.1
      have t := hs.2
      refine ⟨hu,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals simp [q,addStop,zero] at *
      all_goals first | omega | exact t
    have eq : balance r u q 2=balance r v p (greedy r v p) := by
      simp [q,addStop,balance,zero,xx,hb] <;> omega
    have dom : Dom (out r u q 2) (out r v p (greedy r v p)) := by
      refine ⟨?_,?_,?_⟩
      · simp [out,P2775Temporal.AFBridge.out,eq]
      · simp [out,P2775Temporal.AFBridge.out,q,addStop,zero]
        omega
      · rw [P2775Temporal.AFBridge.out_net,P2775Temporal.AFBridge.out_net]
        simp [P2775Temporal.AFBridge.net,key,q,addStop,hb,zero] at hk ⊢
        omega
    have cost : (fee r q 2 : Int) ≤ (fee r p (greedy r v p) : Int)+4 := by
      simp [fee,q,addStop,zero,xx]
      split <;> omega
    have gd:=dom_trans (greedy_dom lq) dom
    have cc:=dom_cut dom
    have gc:=greedy_step_cost lq
    change cut (out r u q 2)≤cut (out r v p (greedy r v p)) at cc
    change (fee r q (greedy r u q):Int)+cut (out r u q (greedy r u q))≤(fee r q 2:Int)+cut (out r u q 2) at gc
    exact ⟨q,greedy_legal lq,gd,by omega⟩

#print axioms middle_first_dom

theorem slot_short_cover {u v:P2775Temporal.AFBridge.Label} {q:Raw} {qs:List Raw} {w:State} {c:Int}
    (hu:Valid u.v) (hv:Valid v.v) (hk:CompKey u v) (h:Better u v)
    (hs:P2775Temporal.AFBridge.Station q.r)
    (tr:RawTrace v.v (q::qs) w c) (hzero:w.b=0):
    ∃ ps z m,ps.map Raw.r=(q::qs).map Raw.r ∧ RawTrace u.v ps z m∧
      z.b=0∧Dom z w∧u.c+m≤v.c+c := by
  rcases slot_same_or_gap hu hv hk h with ⟨dom,hcost⟩|⟨hm,hm',hcost⟩
  · obtain ⟨ps,z,m,hp,hr,hz,hg,hd,hc⟩:=trace_dom_zero tr hu dom hzero
    exact ⟨ps,z,m,hp,hr,hz,hd,by omega⟩
  · -- Clone old trace greedily first, preserving rows and endpoint.
    obtain ⟨xs,w',c',hx,htr,hz',hg,hd,hc⟩:=trace_dom_zero tr hv (by simp [Dom]) hzero
    cases xs with
    | nil=>simp at hx
    | cons q' xs=>
      have eq:q'.r=q.r:=(List.cons.inj hx).1
      have restRows:xs.map Raw.r=qs.map Raw.r:=(List.cons.inj hx).2
      cases htr with
      | @cons _ _ _ _ n legal tail =>
        have gx:q'.x=greedy q'.r v.v q'.p:=hg.1
        have gl:LegalAF q'.r v.v q'.p (greedy q'.r v.v q'.p):=by rwa [←gx]
        have hstation:P2775Temporal.AFBridge.Station q'.r:=by rwa [eq]
        obtain ⟨pick,hl,dom,hfee⟩:=middle_first_dom hu hm hm' hk.1 hk.2.1 hstation gl
        rw [←gx] at dom hfee
        obtain ⟨ps,z,m,hp,hr,hz,_,hd',hle⟩:=trace_dom_zero tail (out_valid hl) dom hz'
        let a:Raw:=⟨q'.r,pick,greedy q'.r u.v pick⟩
        have final:=RawTrace.cons (q:=a) hl hr
        refine ⟨a::ps,z,_,by simp [a,eq,hp,restRows],final,hz,dom_trans hd' hd,?_⟩
        change u.c+((fee q'.r pick (greedy q'.r u.v pick):Int)+cut (out q'.r u.v pick (greedy q'.r u.v pick))+m)≤v.c+c
        change (fee q'.r pick (greedy q'.r u.v pick):Int)+cut (out q'.r u.v pick (greedy q'.r u.v pick))≤
          (fee q'.r q'.p q'.x:Int)+cut (out q'.r v.v q'.p q'.x)+4 at hfee
        change (fee q'.r q'.p q'.x:Int)+cut (out q'.r v.v q'.p q'.x)+n≤c at hc
        omega

#print axioms slot_short_cover

-- A short certificate is a real finite prefix ending at zero followed by
-- a legal full suffix, and includes its cost. The row sequence is unchanged.
def ShortBudget (xs:List Entry) (front post:List Layer) (B:Int):Prop :=
  ∃ e∈xs,∃ qs w c n,qs.map Raw.r=front∧RawTrace e.state qs w c∧w.b=0∧
    Run w post n∧e.cost+c+n≤B

theorem directory_short_cover {xs:List Entry} {r:Layer} {rs post:List Layer} {B:Int}
    (hv:∀ e∈xs,Valid e.state) (hs:P2775Temporal.AFBridge.Station r)
    (g:ShortBudget xs (r::rs) post B):
    ShortBudget (AFMainLocal.directory xs) (r::rs) post B:=by
  obtain ⟨e,he,qs,w,c,n,hqs,hr,hzero,hpost,hB⟩:=g
  have hl:AFMainLocal.asLabel e∈xs.map AFMainLocal.asLabel:=List.mem_map.mpr ⟨e,he,rfl⟩
  obtain ⟨u,hu,hk,hbetter⟩:=compress_covered hl
  obtain ⟨v,hv',heq⟩:=List.mem_map.mp (compress_sound hu)
  have huv:Valid u.v:=by rw [←heq];exact hv v hv'
  cases qs with
  | nil=>simp at hqs
  | cons q qs=>
    have eq:q.r=r:=(List.cons.inj hqs).1
    have hst:P2775Temporal.AFBridge.Station q.r:=by rwa [eq]
    obtain ⟨ps,z,m,hp,ht,hz,hd,hcost⟩:=slot_short_cover huv (hv e he) hk hbetter hst hr hzero
    obtain ⟨i,hi,hg⟩:=greedy_complete hpost (AFMainLocal.raw_valid ht huv) hd
    refine ⟨AFMainLocal.asEntry u,List.mem_map.mpr ⟨u,hu,rfl⟩,ps,z,m,i,hp.trans hqs,ht,hz,greedy_sound hg,?_⟩
    change u.c+m+i≤B
    change u.c+m≤e.cost+c at hcost
    omega

theorem trim_short_cover {xs:List Entry} {front post:List Layer} {B:Int}
    (hv:∀ e∈xs,Valid e.state) (g:ShortBudget xs front post B):
    ShortBudget (AFMainLocal.trim xs) front post B:=by
  obtain ⟨e,he,qs,w,c,n,hqs,hr,hzero,hpost,hB⟩:=g
  have spec:=AFMainLocal.trim_spec xs
  rcases spec.2.1 e he with he'|hdrop
  · exact ⟨e,he',qs,w,c,n,hqs,hr,hzero,hpost,hB⟩
  · obtain ⟨u,hbest,hcost,hb⟩:=hdrop
    have hu:=hv u hbest.1
    have hve:=hv e he
    have dom:Dom u.state e.state:=⟨hb,by rw [hbest.2.1];exact hve.2.1,hbest.2.2.1⟩
    obtain ⟨ps,z,m,hp,ht,hz,_,hd,hle⟩:=trace_dom_zero hr hu dom hzero
    obtain ⟨i,hi,hg⟩:=greedy_complete hpost (AFMainLocal.raw_valid ht hu) hd
    exact ⟨u,spec.2.2 _ _ hbest,ps,z,m,i,hp.trans hqs,ht,hz,greedy_sound hg,by omega⟩

theorem normalize_short_cover {xs:List Entry} {r:Layer} {rs post:List Layer} {B:Int}
    (hv:∀ e∈xs,Valid e.state) (hs:P2775Temporal.AFBridge.Station r)
    (g:ShortBudget xs (r::rs) post B):
    ShortBudget (AFMainLocal.trim (AFMainLocal.directory xs)) (r::rs) post B:=
  trim_short_cover (fun e he=>hv e (AFMainLocal.directory_in he)) (directory_short_cover hv hs g)

#print axioms directory_short_cover
#print axioms trim_short_cover
#print axioms normalize_short_cover
end AFVirtualShort
