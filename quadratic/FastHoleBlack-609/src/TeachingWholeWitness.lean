import TeachingHistory
namespace TeachingWholeWitness
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open P2775Temporal.AFBridge P2775Temporal.Scan TeachingLockedCount TeachingChoiceTrace TeachingHistory TeachingRunBridge TeachingPrice TeachingBridge TeachingOnlyUnlock

-- Original exact physical solution, its genuinely selected full
-- Routing, and the greedily normalized teaching trace that preserves
-- precisely its release multiplicities and parking positions.
def HistoryNet (T:RootedTree) (W:World) (B:Nat):Prop:=
  ∃ t p d y J e h P L rs f,
    ArithmeticOffer T W.robot W.holes t p∧
    NetEntry T W.robot W.holes d y J e∧Axis T y W.robot h∧
    P2775Temporal.Good T y P∧Routing T y P J L∧
    e+d.length+routePrice T y P L≤B∧
    ChoiceGreedy (initial t) rs f∧rs.map Prod.fst=Scan.rows T W.robot W.holes∧
    SourceRead T y h 1 P L (exactSeed t p) rs∧
    (p:Int)+f+T.dep W.robot≤B

theorem real_history {T:RootedTree} {W:World} {B:Nat}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (real:RealBudget T W B):HistoryNet T W B:=by
  obtain ⟨t,p,E,dd,Q,F,u,k,i,off,debit,front,nb,g,sel,au,lk,ic,budget⟩:=real
  have co:CountOffer T W.robot W.holes t p:=
    (station_offer_iff vs ns va ha t p).mpr (off.real vs ns va ha)
  obtain ⟨d,y,h,H,p0,P,c,r,counts,rear,low,cap,neg,rg,price⟩:=co
  obtain ⟨ax,_,_⟩:=counts.axis vs ns va ha
  have div:Divide T y W.robot h P Q:=⟨ax,rear,low,front⟩
  obtain ⟨J,entry,agree,keep⟩:=counts.real vs ns va ha (debit.donate vs)
  obtain ⟨R,U0,K0,I0,rg',ua,kl,ii,rfee⟩:=rg.real.congr ax keep
  have bi:i.length=c:=by rw [neg,Int.natAbs_neg] at ic;simp at ic;exact ic
  obtain ⟨U,us,ut⟩:=match_wires (ua.trans au.symm)
  obtain ⟨K,ks,kt⟩:=match_wires (kl.trans lk.symm)
  obtain ⟨I,is,it⟩:=match_wires (bi.trans ii.symm)
  have both:Both T y W.robot h P Q J E R U K I F:=by
    rw [Both,us,ut,ks,kt,is,it]
    exact ⟨rg',g⟩
  have al:U.length=t.a:=by rw [←ut] at au;simpa using au
  have ll:K.length=t.l:=by rw [←kt] at lk;simpa using lk
  have cc:I.length=t.b.natAbs:=by rw [←is] at ic;simpa using ic
  have route:=div.rebuild both agree
  have pk:=ax.join rear low front
  have fee:=ax.price (div.blocks both)
  rw [us,ut,ks,kt,is,it,rfee] at fee
  have dep:=ax.dep
  have len:(joinStops h P Q).length=P.length+Q.length:=by simp [joinStops]
  have bd:p0+dd+d.length+routePrice T y (joinStops h P Q) (laid R U K I F)≤B:=by
    unfold routePrice
    rw [fee,len,al,ll,cc,neg,Int.natAbs_neg]
    simp only [Int.natAbs_ofNat]
    omega
  have sel':Selected T W.robot Q E F (I.map Prod.fst):=by rwa [is]
  obtain ⟨rs,f,g',rows,read,le⟩:=
    physical_plan_history div both agree va off nb debit sel' al ll cc
  rw [ut,kt,is] at le
  refine ⟨t,p,d,y,J,p0+dd,h,joinStops h P Q,laid R U K I F,rs,f,off,entry,ax,pk,route,bd,g',rows,read,?_⟩
  omega

theorem history_sound {T:RootedTree} {W:World} {B:Nat}
    (vs:T.valid W.robot) (ns:W.robot≠T.root)
    (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true)
    (hist:HistoryNet T W B):SolvesWithin T W B:=by
  obtain ⟨t,p,d,y,J,e,h,P,L,rs,f,off,entry,ax,pk,route,budget,g,rows,read,le⟩:=hist
  apply (net_budget_iff vs va ha B).mpr
  refine .inr ⟨ns,d,y,J,e,P,travel T L,entry,pk,exact_tagged.mpr ⟨L,route,Nat.le_refl _⟩,?_⟩
  unfold routePrice at budget
  omega

theorem history_budget_iff {T:RootedTree} {W:World} {B:Nat}
    (vs:T.valid W.robot) (va:ValidHoles T.cutTree W.holes) (ha:W.holes W.robot=true):
    SolvesWithin T W B↔W.robot=T.root∨W.robot≠T.root∧HistoryNet T W B:=by
  rw [real_budget_iff vs va ha B]
  apply or_congr_right
  apply and_congr_right
  intro ns
  constructor
  · exact real_history vs ns va ha
  · intro g
    exact ((real_budget_iff vs va ha B).mp (history_sound vs ns va ha g)).resolve_left ns |>.2

#print axioms real_history
#print axioms history_sound
#print axioms history_budget_iff
end TeachingWholeWitness
