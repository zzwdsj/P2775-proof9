import AFUnitSaturation
import AFProjectKernel
namespace AFParking
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut
abbrev stock:=AFFixed.stock

def mode (park:Bool):Nat:=if park then 1 else 0
def repick (p:Pick) (park:Bool):Pick:={p with stop:=mode park,y:=1+mode park}
def stepAvail (k a:Int) (park:Bool):Int:=if park then k-2 else a-1
def stopCount : List Bool→Nat
  | []=>0
  | z::zs=>mode z+stopCount zs

-- Each rewritten row is exactly the original supplier choice with new
-- parking decision. All spends and releases are forced to N, and debt
-- must remain positive. The feasibility conditions below are solely
-- immediate stock and original station geometry.
inductive AvailPlan (k:Int) : Int→List (Layer×Pick)→List Bool→Int→Prop
  | nil (a:Int):AvailPlan k a [] [] a
  | cons {a r p z xs zs u} (ha:1+(mode z:Int)≤a)
      (hc:mode z≤r.canStop) (ht:r.terminal=false)
      (tail:AvailPlan k (stepAvail k a z) xs zs u):
      AvailPlan k a ((r,p)::xs) (z::zs) u

def picks : List (Layer×Pick)→List Bool→List (Layer×Pick)
  | (r,p)::xs,z::zs=>(r,repick p z)::picks xs zs
  | _,_=>[]
def oldModes (xs:List (Layer×Pick)):List Bool:=xs.map (fun q=>q.2.stop=1)

-- Genuine saturated AF row yields exactly the parking coordinate
-- recurrence a-1 or k-2. Its next locked mass is the complement.
theorem sat_avail (r:Layer) (t:State) (p:Pick) (g:AFFixed.Saturated r t p):
    (out r t p (greedy r t p)).a=stepAvail (stock t) t.a (p.stop=1) := by
  have hx:=g.spend
  have hp:=g.legal.bit
  have hb:=g.positive
  have hneg:balance r t p (greedy r t p)<0:=by
    change 0<max 0 (-(balance r t p (greedy r t p))) at hb
    omega
  have hzero:max 0 (balance r t p (greedy r t p))=0:=by omega
  unfold stepAvail stock AFFixed.stock
  simp only [out,P2775Temporal.AFBridge.out,hzero,hx,Int.add_zero,decide_eq_true_eq]
  by_cases hs:p.stop=1
  · rw [hx] at hzero
    simp [hs] at hzero ⊢
    rw [hzero];omega
  · have h0:p.stop=0:=by omega
    rw [hx] at hzero
    simp [h0] at hzero ⊢
    rw [hzero];omega

theorem original_avail_plan {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c):AvailPlan (stock t) t.a xs (oldModes xs) u.a := by
  induction h with
  | nil=>exact .nil _
  | @cons t r p xs u n g tail ih=>
    have hs:=(AFFixed.fixed_step r t p g).1
    have ha:=sat_avail r t p g
    have hu:=g.legal.available
    have hsp:=g.spend
    have hb:=g.legal.bit
    have hmode:mode (p.stop=1)=p.stop:=by
      by_cases h:p.stop=1
      · simp [mode,h]
      · have h0:p.stop=0:=by omega
        simp [mode,h0]
    have ht:r.terminal=false:=by
      by_cases h:r.terminal=true
      · have hy:=g.legal.last h
        have hh:=g.release
        omega
      · exact Bool.eq_false_iff.mpr h
    change AvailPlan (stock t) t.a ((r,p)::xs) ((decide (p.stop=1))::oldModes xs) u.a
    refine .cons (by rw [hmode];omega) (by rw [hmode];exact g.legal.parking) ht ?_
    change stock (out r t p (greedy r t p))=stock t at hs
    rw [hs,ha] at ih
    exact ih

-- A changed parking pick is a genuine LegalAF saturated row whenever
-- its new input stock and debt agree, and availability condition holds.
theorem replay_sat_step {r:Layer} {t v:State} {p:Pick} (g:AFFixed.Saturated r t p)
    (hv:Valid v) (hk:stock v=stock t) (hb:v.b=t.b)
    (z:Bool) (ha:1+(mode z:Int)≤v.a) (hc:mode z≤r.canStop) (ht:r.terminal=false):
    AFFixed.Saturated r v (repick p z) ∧
      (out r v (repick p z) (greedy r v (repick p z))).a=stepAvail (stock t) v.a z ∧
      (out r v (repick p z) (greedy r v (repick p z))).b=(out r t p (greedy r t p)).b ∧
      stock (out r v (repick p z) (greedy r v (repick p z)))=stock t := by
  have hsp:=g.spend
  have hpos:=g.positive
  have hbal:balance r t p (greedy r t p)<0:=by
    change 0<max 0 (-balance r t p (greedy r t p)) at hpos
    omega
  have hpaid:((r.realHole.toNat:Int)+p.m)<t.b:=by unfold balance at hbal;omega
  have hbit:mode z≤1:=by cases z <;> simp [mode]
  have hg:greedy r v (repick p z)=1+(mode z:Int):=by
    unfold greedy
    simp only [repick]
    have hnot:¬(mode z=1∧p.m>0∧v.b<(r.realHole.toNat:Int)+p.m):=by omega
    simp [hnot,Int.min_def]
    omega
  have gn:LegalAF r v (repick p z) (greedy r v (repick p z)):=by
    refine ⟨hv,g.legal.give,g.legal.capacity,hc,hbit,?_,?_,?_,?_,?_⟩
    · intro h;rw [ht] at h;contradiction
    · omega
    · omega
    · rw [hg];exact Int.le_refl _
    · simp [repick]
  have hbal':balance r v (repick p z) (greedy r v (repick p z))=balance r t p (greedy r t p):=by
    unfold balance
    rw [hg,hsp]
    simp [repick,hb]
    omega
  have hn:AFFixed.Saturated r v (repick p z):=by
    refine ⟨gn,hg,by simp [repick],?_⟩
    change 0<max 0 (-balance r v (repick p z) (greedy r v (repick p z)))
    rwa [hbal']
  have hfix:=AFFixed.fixed_step r v (repick p z) hn
  have hs:=sat_avail r v (repick p z) hn
  have hm:decide ((repick p z).stop=1)=z:=by cases z <;> simp [repick,mode]
  rw [hm,hk] at hs
  refine ⟨hn,hs,?_,?_⟩
  · change max 0 (-balance r v (repick p z) (greedy r v (repick p z)))=
      max 0 (-balance r t p (greedy r t p))
    rw [hbal']
  · exact hfix.1.trans hk

theorem oldCount_cons (r:Layer) (p:Pick) (xs:List (Layer×Pick)) (h:p.stop≤1):
    stopCount (oldModes ((r,p)::xs))=p.stop+stopCount (oldModes xs) := by
  unfold oldModes
  simp only [List.map_cons,stopCount]
  by_cases hs:p.stop=1
  · simp [hs,mode]
  · have hz:p.stop=0:=by omega
    simp [hz,mode]

theorem replay_sat_run {t u v:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid v) (hk:stock v=stock t) (hb:v.b=t.b)
    {zs:List Bool} {A:Int}
    (plan:AvailPlan (stock t) v.a xs zs A):
    ∃ w d,AFFixed.SatRun v (picks xs zs) w d∧
      w.a=A∧w.b=u.b∧stock w=stock u∧
      d=c+4*((stopCount zs:Int)-(stopCount (oldModes xs):Int)) := by
  induction h generalizing v zs A with
  | nil=>
    cases plan
    exact ⟨v,0,.nil,rfl,hb,hk,by simp [oldModes,stopCount]⟩
  | @cons t r p xs u n g tail ih=>
    cases plan with
    | @cons _ _ _ z _ zs _ ha hc ht htail=>
      obtain ⟨gn,han,hbn,hkn⟩:=replay_sat_step g hv hk hb z ha hc ht
      have hfix:=(AFFixed.fixed_step r t p g)
      have hfix':=(AFFixed.fixed_step r v (repick p z) gn)
      let oldOut:=out r t p (greedy r t p)
      let newOut:=out r v (repick p z) (greedy r v (repick p z))
      have hstock:stock newOut=stock oldOut:=hkn.trans hfix.1.symm
      have hdebt:newOut.b=oldOut.b:=hbn
      have hvalid:Valid newOut:=out_valid gn.legal
      have htail':AvailPlan (stock oldOut) newOut.a xs zs A:=by
        have hfix1:stock oldOut=stock t:=hfix.1
        rw [hfix1,han]
        exact htail
      obtain ⟨w,d,hr,hA,hb',hk',hcost⟩:=ih hvalid hstock hdebt htail'
      refine ⟨w,_,.cons gn hr,hA,hb',hk',?_⟩
      have hcut:cut newOut=cut oldOut:=by
        unfold cut P2775Temporal.AFBridge.cut
        unfold stock AFFixed.stock at hstock
        change newOut.a+newOut.l+newOut.b=oldOut.a+oldOut.l+oldOut.b
        omega
      have hf_old:=hfix.2.2.1
      have hf_new:=hfix'.2.2.1
      change (fee r p (greedy r t p):Int)=((r.side.take p.m).sum:Int)+4*p.stop at hf_old
      change (fee r (repick p z) (greedy r v (repick p z)):Int)=((r.side.take p.m).sum:Int)+4*mode z at hf_new
      rw [oldCount_cons r p xs g.legal.bit]
      change (fee r (repick p z) (greedy r v (repick p z)):Int)+cut newOut+d=
        (fee r p (greedy r t p):Int)+cut oldOut+n+4*((stopCount (z::zs):Int)-((p.stop+stopCount (oldModes xs):Nat):Int))
      simp only [stopCount,Int.natCast_add]
      omega

theorem sat_run_to_run {t u:State} {xs:List (Layer×Pick)} {c:Int} (h:AFFixed.SatRun t xs u c)
    {rest:List Layer} {d:Int} (tail:Run u rest d):
    Run t (xs.map Prod.fst++rest) (c+d) := by
  induction h with
  | nil=>simpa using tail
  | @cons t r p xs u n g h ih=>
    have hh:=Run.cons g.legal (ih tail)
    simpa [Int.add_assoc] using hh

theorem picks_layers {k a u:Int} {xs:List (Layer×Pick)} {zs:List Bool}
    (h:AvailPlan k a xs zs u): (picks xs zs).map Prod.fst=xs.map Prod.fst := by
  induction h with
  | nil=>rfl
  | cons _ _ _ _ ih=>simp [picks,ih]

-- A candidate that spends at most as many parks and has no less final
-- available inventory (same total inventory and old positive debt)
-- can replace the corresponding actual saturated AF prefix and ANY run suffix.
theorem sat_run_valid {t u:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t):Valid u := by
  induction h with
  | nil=>exact hv
  | cons g h ih=>exact ih (out_valid g.legal)

theorem parking_dominance {t u v:State} {xs:List (Layer×Pick)} {c:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid v) (hk:stock v=stock t) (hb:v.b=t.b)
    {zs:List Bool} {A:Int} (plan:AvailPlan (stock t) v.a xs zs A)
    (more:u.a≤A) {rest:List Layer} {d:Int} (tail:Run u rest d):
    ∃ e,Run v (xs.map Prod.fst++rest) e∧
      e≤c+d+4*((stopCount zs:Int)-(stopCount (oldModes xs):Int)) := by
  obtain ⟨w,m,hr,ha,hb',hk',hc⟩:=replay_sat_run h hv hk hb plan
  have hw:Valid w:=sat_run_valid hr hv
  have hdom:Dom w u:=by
    unfold Dom P2775Temporal.AFBridge.net
    unfold stock AFFixed.stock at hk'
    exact ⟨by omega,by omega,by omega⟩
  obtain ⟨e,he,gr⟩:=greedy_complete tail hw hdom
  have hh:=sat_run_to_run hr (greedy_sound gr)
  rw [picks_layers plan] at hh
  exact ⟨m+e,hh,by omega⟩

end AFParking
#print axioms AFParking.sat_avail
#print axioms AFParking.original_avail_plan
#print axioms AFParking.replay_sat_step

#print axioms AFParking.oldCount_cons
#print axioms AFParking.replay_sat_run
#print axioms AFParking.sat_run_to_run
#print axioms AFParking.picks_layers
#print axioms AFParking.parking_dominance
