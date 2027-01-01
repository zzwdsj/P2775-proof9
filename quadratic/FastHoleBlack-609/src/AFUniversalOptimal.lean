import AFUniversalAlignment
namespace AFUniversalOptimal
open P2775Temporal P2775Tree P2775Concrete P2775Staged P2775Matching P2775Trace P2775Grammar
open P2775Global P2775BridgeTrace P2775Actual P2775Blocked P2775Local
open P2775Temporal.AFBridge P2775Temporal.Scan
open TeachingChoiceTrace TeachingReplayKeys TeachingRunBridge TeachingBridge TeachingPrice
open TeachingCutCount TeachingLockedCount TeachingHistory TeachingOptFilter
open AFUniversalRestore AFUniversalAlignment AFUniversalKeys

theorem all_greedy_high {T:RootedTree} {W:World} {B p:Nat} {t:EntryState}
    {rs:List (Layer×Pick)} {f:Int}
    (vs:T.valid W.robot) (ns:W.robot≠T.root) (va:ValidHoles T.cutTree W.holes)
    (ha:W.holes W.robot=true) (off:ArithmeticOffer T W.robot W.holes t p)
    (g:ChoiceGreedy (initial t) rs f) (shape:rs.map Prod.fst=Scan.rows T W.robot W.holes)
    (bound:(p:Int)+f+T.dep W.robot≤(B:Int)) (opt:Opt T W B) :
    HighStops (exactSeed t p) rs := by
  obtain ⟨n,nle,ks⟩:=initial_reverse_key vs ns off g shape
  have shapes:(keys rs).map Prod.fst=Scan.rows T W.robot W.holes:=by rw [keys_layers,shape]
  obtain ⟨es,r0,read⟩:=replay_keys_exact vs va ks (by rw [shapes];exact List.Subset.refl _)
  rw [shapes] at r0
  obtain ⟨Q,Pulses,Y,D,X,Z,sch,link,task,tip,supply,targets,amount,agree0,direct⟩:=r0.assemble vs va
  obtain ⟨E,fee,F,fu,fk,fi,debit,front,neg,plan,fa,fl,fb,releaseSet,feeBound⟩:=
    replay_restore_exact r0 vs ns off sch link task ((r0.park_count link).trans sch.toCalendar.park_count)
      (sch.demand vs) (tip_price link tip) supply targets amount agree0 direct
  have co:CountOffer T W.robot W.holes t p:=(station_offer_iff vs ns va ha t p).mpr (off.real vs ns va ha)
  obtain ⟨d,y,h,H,p0,P,c,r,counts,rear,low,cap,neg',rg,price⟩:=co
  obtain ⟨ax,_,_⟩:=counts.axis vs ns va ha
  let div:Divide T y W.robot h P Q:=⟨ax,rear,low,front⟩
  obtain ⟨J,entry,agree,keep⟩:=counts.real vs ns va ha debit
  obtain ⟨R,U0,K0,I0,rg',ua,kl,ii,rfee⟩:=rg.real.congr ax keep
  have bi:fi.length=c:=by rw [neg',Int.natAbs_neg] at fb;simp at fb;exact fb
  obtain ⟨U,us,ut⟩:=match_wires (ua.trans fa.symm)
  obtain ⟨K,ks,kt⟩:=match_wires (kl.trans fl.symm)
  obtain ⟨I,is,it⟩:=match_wires (bi.trans ii.symm)
  have both:Both T y W.robot h P Q J E R U K I F:=by
    rw [Both,us,ut,ks,kt,is,it]
    exact ⟨rg',plan⟩
  have al:U.length=t.a:=by rw [←ut] at fa;simpa using fa
  have ll:K.length=t.l:=by rw [←kt] at fl;simpa using fl
  have cc:I.length=t.b.natAbs:=by rw [←is] at fb;simpa using fb
  have route:=div.rebuild both agree
  have pk:=ax.join rear low front
  have rprice:=ax.price (div.blocks both)
  rw [us,ut,ks,kt,is,it,rfee] at rprice
  have dep:=ax.dep
  have len:(joinStops h P Q).length=P.length+Q.length:=by simp [joinStops]
  have bd:p0+fee+d.length+TeachingOnlyUnlock.routePrice T y (joinStops h P Q) (laid R U K I F)≤B:=by
    unfold TeachingOnlyUnlock.routePrice
    rw [rprice,len,al,ll,cc,neg',Int.natAbs_neg]
    simp only [Int.natAbs_ofNat]
    omega
  have sw:=route_swap_optimal vs ns va ha entry bd opt
  have high:=optimal_count_high ax.vy pk route sw
  have order:Chronology rs 1:=by
    unfold Chronology
    have x:=congrArg (List.map Layer.idx) shape
    rw [List.map_map] at x
    change rs.map (fun e=>e.1.idx)=(Scan.rows T W.robot W.holes).map Layer.idx at x
    rw [x]
    have l:=congrArg List.length shape
    simp only [List.length_map,TeachingEntryBridge.rows_length_exact] at l
    rw [l]
    simp [Scan.rows,Scan.row,List.map_map,Function.comp_def]
  have align:∀ q∈rs,(q.2.stop=1↔h+q.1.idx∈layers (joinStops h P Q))∧
      q.2.y=bornCount T y (h+q.1.idx) (laid R U K I F):=by
    intro q qm
    obtain ⟨r,p⟩:=q
    obtain ⟨pos,stop,born⟩:=align_row sch read link plan releaseSet qm
    exact ⟨stop.trans (stop_cut div pos).symm,born.trans (birth_cut_exact div both pos).symm⟩
  have read0:(exactSeed t p).l=liveCount T y (h+1) (joinStops h P Q) (laid R U K I F):=by
    rw [init_l,locked_cut_exact div both agree,ll]
  exact all_reads_high (greedy_history g (exactSeed_state t p) order align read0) high

#print axioms all_greedy_high
end AFUniversalOptimal

