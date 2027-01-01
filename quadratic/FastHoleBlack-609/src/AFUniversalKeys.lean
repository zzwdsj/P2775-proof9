import AFUniversalRestore
import TeachingReplayKeys
namespace AFUniversalKeys
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open P2775Tree P2775Staged P2775Concrete
open TeachingChoiceTrace
open TeachingReplayKeys (Key keys ScanKey receiptKeys)

theorem actual_choice_run {s rs c t} (g:AFUniversalCap.ActualTrace s rs c t) (fin:Finished t) :
    ChoiceRun s (rs.map fun (r,p,_) => (r,p)) c := by
  induction g with
  | nil=>exact .nil fin
  | cons l rest ih=>exact .cons l (ih fin)

theorem choice_reverse {t:EntryState} {v:State} {rs:List (Layer×Pick)} {n:Int}
    (g:ChoiceRun v rs n) (hn:t.need=false) (rel:Dom (norm t) v) :
    ∃ m:Nat,ScanKey t (keys rs) m ∧ (m:Int)≤n := by
  induction g generalizing t with
  | nil h=>exact ⟨0,.nil (finish_back h rel hn),by omega⟩
  | @cons v r p x rs n legal tail ih=>
    let q:=backPick t p x
    have old:=back_legal (t:=t) legal hn
    have h:=back_dom (t:=t) legal hn rel
    have nh:(Scan.out r t q).need=false:=by simp [Scan.out,hn]
    obtain ⟨m,run,le⟩:=ih nh h
    have c:=dom_cut h
    have ce:=norm_cut (Scan.out r t q)
    dsimp [q] at ce
    have f:=back_fee (t:=t) legal
    refine ⟨_,ScanKey.cons (p:=q) old run,?_⟩
    change ((Scan.localFee r (backPick t p x)+Scan.cut (Scan.out r t (backPick t p x))+m:Nat):Int)≤_
    rw [Int.natCast_add,Int.natCast_add]
    omega

theorem greedy_choice_forget {t:State} {rs:List (Layer×Pick)} {n:Int}
    (g:ChoiceGreedy t rs n):ChoiceRun t rs n := by
  induction g with
  | nil h=>exact .nil h
  | cons g _ ih=>exact .cons g ih

theorem unprepay_key {t:EntryState} {ks:List Key} {n i:Nat}
    (g:ScanKey t ks n) (hn:t.need=false) (neg:t.b<0)
    (later:1<i) (order:Scan.Consecutive i (ks.map Prod.fst)):
    ∃ m,ScanKey (pending t) ks m∧m≤n+(i-1) := by
  induction g generalizing i with
  | nil h=>have e:=h.2.2.1;omega
  | @cons t r p ks n legal tail ih=>
    have ord:Scan.Consecutive i (r::ks.map Prod.fst):=order
    obtain ⟨eq,rest⟩:=Scan.consecutive_cons.mp ord
    have nh:(Scan.out r t p).need=false:=by simp [Scan.out,hn]
    by_cases keep:(Scan.out r t p).b<0
    · obtain ⟨leg,outEq⟩:=pending_pass legal hn (by omega)
      obtain ⟨m,gm,le⟩:=ih nh keep (by omega) rest
      have c:=pending_cut keep
      rw [←outEq] at gm c
      exact ⟨_,.cons leg gm,by omega⟩
    · obtain ⟨leg,outEq,fee⟩:=donate_crossing legal hn (by omega) neg (by omega)
      rw [←outEq] at tail
      exact ⟨_,ScanKey.cons (p:=donatePick r p) leg tail,by rw [outEq];omega⟩

theorem probe_reverse_raw_key {r:Layer} {t:EntryState} {p:Pick} {ks:List Key} {n:Nat}
    (g:Scan.Legal r (probeSeed t) p) (tail:ScanKey (Scan.out r (probeSeed t) p) ks n)
    (hn:t.need=true) (hb:t.b≤0) (hr:r.realHole=false) (hi:r.idx=1)
    (hx:probeQ t≤p.x) (order:Scan.Consecutive 2 (ks.map Prod.fst)):
    ∃ k≤Scan.localFee r p+Scan.cut (Scan.out r (probeSeed t) p)+n,
      ScanKey t (TeachingReplayKeys.key r p::ks) k := by
  have legal:=back_probe_legal g hn hb hr hx
  have eq:=back_probe_out g hn hb hr hi hx
  have fee:=back_probe_fee g hb hr hi
  by_cases hc:crossFirst r t p=true
  · have e':Scan.out r t (backProbePick r t p)=Scan.out r (probeSeed t) p:=by simpa [backProbeResult,hc] using eq
    rw [←e'] at tail
    exact ⟨_,by rw [e'];omega,ScanKey.cons (p:=backProbePick r t p) legal tail⟩
  · have neg:(Scan.out r (probeSeed t) p).b<0:=by simpa [crossFirst] using hc
    have nh:(Scan.out r (probeSeed t) p).need=false:=by simp [Scan.out,probeSeed]
    obtain ⟨m,run,le⟩:=unprepay_key tail nh neg (by decide:1<2) order
    have e':Scan.out r t (backProbePick r t p)=pending (Scan.out r (probeSeed t) p):=by simpa [backProbeResult,hc] using eq
    have fee':=pending_cut neg
    rw [←e'] at run fee'
    exact ⟨_,by omega,ScanKey.cons (p:=backProbePick r t p) legal run⟩

theorem probe_reverse_key {r:Layer} {t:EntryState} {p:Pick} {rs:List (Layer×Pick)} {n:Int}
    (g:ChoiceGreedy (norm (probeSeed t)) ((r,p)::rs) n)
    (hn:t.need=true) (hb:t.b≤0) (hr:r.realHole=false) (hi:r.idx=1)
    (order:Scan.Consecutive 2 ((keys rs).map Prod.fst)) :
    ∃ k:Nat,(k:Int)≤n∧ScanKey t (keys ((r,p)::rs)) k := by
  cases g with
  | @cons _ _ _ _ m legal tail=>
    let v:=norm (probeSeed t)
    let x:=greedy r v p
    let q:=backPick (probeSeed t) p x
    have hx:(q.x:Int)=min ((probeSeed t).a:Int) x:=back_x (t:=probeSeed t) (p:=p) legal.nonneg
    have neg:=seed_negative hb
    have e:max 0 (probeSeed t).b=0:=by simp only [Int.max_def];split <;> omega
    have ea:v.a=((probeSeed t).a:Int):=by simp [v,norm,e]
    have hu:=legal.available
    have xeq:(q.x:Int)=x:=by
      change x≤v.a at hu
      rw [ea] at hu
      rw [hx]
      simp only [Int.min_def];split <;> omega
    have qx:probeQ t≤q.x:=by have h:=probe_greedy_x hb legal;change (probeQ t:Int)≤x at h;omega
    have dom:Dom (norm (probeSeed t)) v:=by simp [v,Dom]
    have oldLegal:=back_legal (t:=probeSeed t) legal rfl
    have d:=back_dom (t:=probeSeed t) legal rfl dom
    have nh:(Scan.out r (probeSeed t) q).need=false:=by simp [Scan.out,probeSeed]
    obtain ⟨k,run,le⟩:=choice_reverse (greedy_choice_forget tail) nh d
    have c:=dom_cut d
    have ce:=norm_cut (Scan.out r (probeSeed t) q)
    have f:=back_fee (t:=probeSeed t) legal
    change Scan.localFee r q≤fee r p x at f
    change AFBridge.cut (norm (Scan.out r (probeSeed t) q))≤AFBridge.cut (AFBridge.out r v p x) at c
    obtain ⟨z,bound,run'⟩:=probe_reverse_raw_key oldLegal run hn hb hr hi qx order
    change z≤Scan.localFee r q+Scan.cut (Scan.out r (probeSeed t) q)+k at bound
    exact ⟨z,by change (z:Int)≤(fee r p x:Int)+AFBridge.cut (AFBridge.out r v p x)+m;omega,run'⟩

theorem keys_layers (rs:List (Layer×Pick)) : (keys rs).map Prod.fst=rs.map Prod.fst:=by
  simp [keys,TeachingReplayKeys.key,List.map_map,Function.comp_def]

theorem initial_reverse_key {T:RootedTree} {s p:Nat} {A:Holes} {t:EntryState}
    (vs:T.valid s) (ns:s≠T.root) (o:ArithmeticOffer T s A t p)
    {rs:List (Layer×Pick)} {n:Int} (g:ChoiceGreedy (initial t) rs n)
    (shape:rs.map Prod.fst=Scan.rows T s A) :
    ∃ k:Nat,(k:Int)≤n∧ScanKey t (keys rs) k := by
  obtain ⟨hb,flag⟩:=offer_flags o
  cases hn:t.need
  · have gg:ChoiceRun (norm t) rs n:=by simpa [initial,hn] using greedy_choice_forget g
    obtain ⟨k,run,le⟩:=choice_reverse gg hn (choice_norm_dom _)
    exact ⟨k,le,run⟩
  · obtain ⟨r,tail,eq,hi,hr,order⟩:=rows_first (A:=A) vs ns
    have hreal:r.realHole=false:=hr.trans (flag hn)
    cases rs with
    | nil=>simp [eq] at shape
    | cons a rs=>
      rcases a with ⟨r',pick⟩
      have ee:r'=r ∧ rs.map Prod.fst=tail:=by simpa [eq] using shape
      have hrow:=ee.1
      subst r'
      have og:ChoiceGreedy (norm (probeSeed t)) ((r,pick)::rs) n:=by simpa [initial,hn] using g
      exact probe_reverse_key og hn hb hreal hi (by rw [keys_layers,ee.2];exact order)

theorem replay_keys_exact {T:RootedTree} {s:Nat} {A:Holes} {t:EntryState} {ks:List Key} {n:Nat}
    (vs:T.valid s) (va:ValidHoles T.cutTree A) (g:ScanKey t ks n)
    (sub:(ks.map Prod.fst)⊆Scan.rows T s A) :
    ∃ es,Replay T s A t (ks.map Prod.fst) es n ∧ receiptKeys es=ks := by
  induction g with
  | nil d=>exact ⟨[],.nil d,rfl⟩
  | @cons t r p ks n legal tail ih=>
    have rr:r∈Scan.rows T s A:=sub (by simp [TeachingReplayKeys.key])
    obtain ⟨i,lo,hi,rfl⟩:=row_mem.mp rr
    obtain ⟨U,D,dr⟩:=row_draw vs va lo hi legal
    obtain ⟨es,h,e⟩:=ih (fun x m=>sub (by simp [m]))
    refine ⟨_,.cons legal dr h,?_⟩
    change TeachingReplayKeys.key _ _::receiptKeys es=_
    rw [e]

#print axioms choice_reverse
#print axioms unprepay_key
#print axioms probe_reverse_key
#print axioms initial_reverse_key
#print axioms replay_keys_exact
end AFUniversalKeys

