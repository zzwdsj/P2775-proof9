import AFPriceParking
import AFUnitSaturation
namespace AFPricePhysical
open P2775Temporal P2775Staged P2775Concrete P2775Tree
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice
open AFParkGreedy AFParkCoords AFParking
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

def rawPairs (rs:List Raw):List (Layer×Pick):=rs.map (fun q=>(q.r,q.p))
def rowGood (t:State) (q:Raw):Prop :=
  q.x=greedy q.r t q.p ∧ 1+(q.p.stop:Int)≤t.a ∧ q.p.y=1+q.p.stop ∧
  0<(out q.r t q.p q.x).b

-- A full-available row with positive outgoing debt necessarily has
-- no direct-discount exception, hence greedy spend is exactly N.
theorem greedy_full_if_positive {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hg:x=greedy r t p)
    (ha:1+(p.stop:Int)≤t.a) (hb:0<(out r t p x).b):
    greedy r t p=1+(p.stop:Int) := by
  have hneg:balance r t p x<0:=by change 0<max 0 (-balance r t p x) at hb;omega
  unfold greedy at hg ⊢
  by_cases hd:p.stop=1∧p.m>0∧t.b<(r.realHole.toNat:Int)+p.m
  · simp [hd,Int.min_def] at hg ⊢
    unfold balance at hneg
    split at hg <;> omega
  · simp [hd,Int.min_def]
    omega

theorem rowGood_sat {q:Raw} {t:State} (g:LegalAF q.r t q.p q.x) (h:rowGood t q):
    AFFixed.Saturated q.r t q.p := by
  obtain ⟨hg,ha,hy,hb⟩:=h
  have hsp:=greedy_full_if_positive g hg ha hb
  refine ⟨by rw [←hg];exact g,hsp,hy,?_⟩
  rw [←hg]
  exact hb

-- Maximal initial good block cut from a genuine RawTrace, not from an
-- assumed saturation invariant. End boundary exposes exact next failed
-- condition. Global high-unit lemmas rule out missing release/zero-lock
-- on the corresponding physical optimum; §5 handles short debt and zero.
theorem split_sat_prefix {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c):
    ∃ pre post mid a b,qs=pre++post ∧
      RawTrace t pre mid a∧ AFFixed.SatRun t (rawPairs pre) mid a ∧
      RawTrace mid post u b∧a+b=c ∧
      (post=[]∨∃ q tail,post=q::tail∧¬rowGood mid q) := by
  induction h with
  | nil t=>
    exact ⟨[],[],t,0,0,rfl,.nil _,.nil,.nil _,by omega,.inl rfl⟩
  | @cons t q qs u n g h ih=>
    classical
    by_cases hg:rowGood t q
    · obtain ⟨pre,post,mid,a,b,hqs,hpre,hs,hpost,hcost,hboundary⟩:=ih
      refine ⟨q::pre,post,mid,_,b,by simp [hqs],.cons g hpre,?_,hpost,?_,hboundary⟩
      · have gSat:=rowGood_sat g hg
        have he:q.x=greedy q.r t q.p:=hg.1
        have hs':AFFixed.SatRun (P2775Temporal.AFBridge.out q.r t q.p (greedy q.r t q.p)) (rawPairs pre) mid a:=by
          rw [←he];exact hs
        have hh:=AFFixed.SatRun.cons gSat hs'
        change AFFixed.SatRun t ((q.r,q.p)::rawPairs pre) mid
          ((fee q.r q.p (greedy q.r t q.p):Int)+P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out q.r t q.p (greedy q.r t q.p))+a) at hh
        rw [←he] at hh
        exact hh
      · omega
    · exact ⟨[],q::qs,t,0,_,rfl,.nil _,.nil,.cons g h,by omega,.inr ⟨q,qs,rfl,hg⟩⟩

theorem rawPairs_layers (qs:List Raw):(rawPairs qs).map Prod.fst=qs.map Raw.r := by
  simp [rawPairs,List.map_map,Function.comp_def]

-- A candidate incoming row is genuinely reached by an original physical
-- entry offer plus a legal normalized trace over the EXACT same prior
-- main-road layers. Candidate cost includes that real entry fee and trace.
def RealEntry (T:RootedTree) (s:Nat) (A:Holes) (pre:List Layer) (e:Entry):Prop :=
  ∃ (t:EntryState) (p:Nat) (qs:List Raw) (c:Int),ArithmeticOffer T s A t p ∧
    qs.map Raw.r=pre ∧ RawTrace (P2775Temporal.AFBridge.initial t) qs e.state c ∧ e.cost=(p:Int)+c

theorem physical_from_real_entry {T:RootedTree} {s:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre post:List Layer} {e:Entry} {c:Int}
    (hrows:rows T s A=pre++post) (he:RealEntry T s A pre e) (hr:Run e.state post c):
    ∃ n,SolvesWithin T ⟨s,A⟩ n∧(n:Int)≤e.cost+c+T.dep s := by
  obtain ⟨t,p,qs,a,hof,hm,hpre,hcost⟩:=he
  have hh:=AFShort.rawTrace_append_run hpre hr
  rw [hm,←hrows] at hh
  have hpos:=AFSaturation.run_cost_nonneg hh
  let f:Nat:=(a+c).toNat
  have hcast:(f:Int)=a+c:=by dsimp [f];omega
  have hg:∃ n≤(f:Int),GreedyRun (P2775Temporal.AFBridge.initial t) (rows T s A) n:=by
    have hv:Valid (P2775Temporal.AFBridge.initial t):=by unfold P2775Temporal.AFBridge.initial;exact norm_valid _
    exact (greedy_budget_iff hv f).mp ⟨a+c,by omega,hh⟩
  have hB:AFBudget T ⟨s,A⟩ (p+f+T.dep s):=⟨t,p,f,hof,hg,by simp⟩
  have hsol:= (solves_af_iff (W:=⟨s,A⟩) vs va ha (p+f+T.dep s)).mpr (.inr ⟨ns,hB⟩)
  exact ⟨_,hsol,by simp;omega⟩

-- In a globally optimal ORIGINAL world, all genuine reachable incoming
-- rows allow the four-tier/parking replacement with equal total optimum.
-- The physical upper bound cannot be strict because of PhysicalOpt.
theorem global_four_price_parking {T:RootedTree} {s B:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    {pre rest:List Layer} {t u:State} {xs:List (Layer×Pick)} {c d cost:Int}
    (h:AFFixed.SatRun t xs u c) (hv:Valid t)
    (hA:2≤t.a) (hl:1≤t.l) (hk:4≤AFFixed.stock t) (hb:0<u.b)
    (hs:∀ r∈xs.map Prod.fst,r.side.Pairwise (·≤·))
    (S:Stations) (hS:S.pos=stationCoords 0 xs) (hgap:noBigGap S (AFFixed.stock t))
    (E:List Entry) (hold:⟨t,cost⟩∈E)
    (hE:∀ e∈E,feasible e (xs.map Prod.fst) (AFFixed.stock t) u.b)
    (hReal:∀ e∈E,RealEntry T s A pre e)
    (hrows:rows T s A=pre++(xs.map Prod.fst++rest))
    (tail:Run u rest d)
    (opt:AFGlobal.PhysicalOpt T s A B) (hc:(B:Int)=cost+c+d+T.dep s):
    ∃ emin∈E, (∀ f∈E,rowBase emin (xs.map Prod.fst) u.b≤rowBase f (xs.map Prod.fst) u.b)∧
      ∃ δ≤3,∃ e,isTier E (xs.map Prod.fst) u.b (rowBase emin (xs.map Prod.fst) u.b) δ e∧
      ∃ ys:List (Layer×Pick),ys.map Prod.fst=xs.map Prod.fst ∧ quota ys ∧
      baseFee 0 ys=centerFee 0 (xs.map Prod.fst)+AFProject.pref (priceList 0 (xs.map Prod.fst)) (mass e (xs.map Prod.fst) u.b).toNat∧
      ∃ w m,AFFixed.SatRun e.state ys w m∧w.b=u.b∧AFFixed.stock w=AFFixed.stock u∧u.a≤w.a∧
      (∃ q j, (xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) q∧
        (∀ i<q,¬(xs.length:Int)≤reach S (AFFixed.stock t) (AFFixed.stock t-1) i)∧
        q≤j∧j≤q+3∧realCount S (AFFixed.stock t) e.state.a j∧
        stopCount (oldModes ys)=j∧w.a=reach S (AFFixed.stock t) e.state.a j-xs.length)∧
      SolvesWithin T ⟨s,A⟩ B := by
  obtain ⟨emin,hm,hmin,δ,hδ,e,hte,ys,hy,hq,hbase,w,m,hr,hb',hk',ha',hpark,n,hfull,hcost⟩:=
    four_price_parking h hv hA hl hk hb hs S hS hgap cost E hold hE tail
  obtain ⟨N,hsol,hupper⟩:=physical_from_real_entry vs ns va ha hrows (hReal e hte.1) hfull
  have hlower:=opt N hsol
  have hN:N=B:=by omega
  exact ⟨emin,hm,hmin,δ,hδ,e,hte,ys,hy,hq,hbase,w,m,hr,hb',hk',ha',hpark,hN▸hsol⟩

end AFPricePhysical
#print axioms AFPricePhysical.greedy_full_if_positive
#print axioms AFPricePhysical.rowGood_sat
#print axioms AFPricePhysical.split_sat_prefix
#print axioms AFPricePhysical.rawPairs_layers
#print axioms AFPricePhysical.physical_from_real_entry
#print axioms AFPricePhysical.global_four_price_parking

