import TeachingChoiceTrace
namespace TeachingReplayKeys
open P2775Temporal P2775Temporal.AFBridge P2775Temporal.Scan
open P2775Tree P2775Staged P2775Concrete
open TeachingChoiceTrace
abbrev Key:=Layer×Nat×Nat

def key (r:Layer) (p:Pick):Key:=⟨r,p.stop,p.y⟩
def keys (rs:List (Layer×Pick)):List Key:=rs.map (fun e=>key e.1 e.2)
def receiptKeys (es:List Receipt):List Key:=es.map (fun e=>key e.layer e.pick)

inductive ScanKey : EntryState→List Key→Nat→Prop where
  | nil {t}:Scan.Done t→ScanKey t [] 0
  | cons {t r p rs n}:Scan.Legal r t p→ScanKey (Scan.out r t p) rs n→
      ScanKey t (key r p::rs) (Scan.localFee r p+Scan.cut (Scan.out r t p)+n)

theorem replay_key_run {T:RootedTree} {s:Nat} {A:Holes} {t:EntryState} {rs:List Layer} {es:List Receipt} {n:Nat}
    (g:Replay T s A t rs es n):
    ScanKey t (receiptKeys es) n:=by
  induction g with
  | nil d => exact .nil d
  | cons g _ _ ih => exact .cons g ih

theorem receipt_key_layers (es:List Receipt):(receiptKeys es).map Prod.fst=es.map Receipt.layer:=by
  simp [receiptKeys,key,List.map_map,Function.comp_def]

theorem scan_key_norm {t:EntryState} {ks:List Key} {n:Nat}
    (g:ScanKey t ks n) (hn:t.need=false):
    ∃ rs,ChoiceRun (norm t) rs n∧keys rs=ks:=by
  induction g with
  | nil h =>
    obtain ⟨a,l,b,_⟩:=h
    exact ⟨[],.nil (by simp [Finished,norm,a,l,b]),rfl⟩
  | @cons t r p ks n legal tail ih =>
    have nh:(Scan.out r t p).need=false:=by simp [Scan.out,hn]
    obtain ⟨rs,h,eq⟩:=ih nh
    have e:=norm_out legal hn
    rw [e] at h
    have f:=norm_fee legal hn
    have c:=norm_cut (Scan.out r t p)
    rw [e] at c
    refine ⟨(r,p)::rs,?_,by change key r p::keys rs=key r p::ks;rw [eq]⟩
    exact by simpa only [Int.natCast_add,f,c] using
      (ChoiceRun.cons (norm_legal legal hn) h)

theorem absorb_key {t:EntryState} {ks:List Key} {n:Nat}
    (g:ScanKey t ks n) (hp:0<t.b):ScanKey (absorbOne t) ks n:=by
  induction g with
  | nil h=>have eq:=h.2.2.1;omega
  | @cons t r p ks n legal tail ih=>
    by_cases h:0<(Scan.out r t p).b
    · have eq:=absorb_out legal
      have rn:=ih h
      have c:=absorb_cut h
      rw [←eq] at rn c
      rw [←c]
      exact .cons (absorb_legal legal) rn
    · obtain ⟨g,e,f⟩:=absorb_use legal hp (by omega)
      rw [←e] at tail
      rw [←e,←f]
      exact .cons g tail

theorem scan_key_prepay {t:EntryState} {ks:List Key} {n i:Nat}
    (run:ScanKey t ks n) (need:t.need=true) (later:1<i)
    (order:Consecutive i (ks.map Prod.fst)):
    ∃ m,ScanKey (prepaid t) ks m∧m+(i-1)≤n:=by
  induction run generalizing i with
  | nil d=>have no:=d.2.2.2;rw [need] at no;contradiction
  | @cons t r p ks n g tail ih=>
    change Consecutive i (r::ks.map Prod.fst) at order
    obtain ⟨eq,h⟩:=consecutive_cons.mp order
    have lim:=g.debit
    rw [need] at lim
    simp only [Bool.toNat_true] at lim
    by_cases z:p.give=0
    · have legal:Scan.Legal r (prepaid t) p:=⟨by simp [z],g.capacity,g.parking,g.bit,g.last,
        g.available,g.use,g.release⟩
      have outEq:Scan.out r (prepaid t) p=prepaid (Scan.out r t p):=by
        simp [prepaid,Scan.out,own,show r.idx≠1 by omega] <;> omega
      have n':(Scan.out r t p).need=true:=by simp [Scan.out,need,z]
      obtain ⟨m,rn,le⟩:=ih n' (by omega) h
      rw [←outEq] at rn
      refine ⟨_,.cons legal rn,?_⟩
      rw [outEq]
      have c:=prepaid_cut (Scan.out r t p)
      omega
    · obtain ⟨l,e,fee⟩:=g.cancel (by omega) (by omega)
      rw [←e] at tail
      refine ⟨_,ScanKey.cons (p:=cancelGive r p) l tail,?_⟩
      rw [e];omega

theorem shifted_key {r:Layer} {t:EntryState} {p:Pick} {ks:List Key} {n:Nat}
    (g:ScanKey (Scan.out r t p) ks n):
    ScanKey (shiftedOut r t p) ks n∧Scan.cut (shiftedOut r t p)=Scan.cut (Scan.out r t p):=by
  unfold shiftedOut
  by_cases h:shiftFirst r t p=true
  · have hp:0<(Scan.out r t p).b:=by simp [shiftFirst] at h;exact h.2
    simp [h,absorb_cut hp,absorb_key g hp]
  · simp [h,g]

theorem probe_key_forward {t:EntryState} {ks:List Key} {n:Nat}
    (g:ScanKey t ks n) (hn:t.need=true)
    (first:∀ k∈ks.head?,k.1.realHole=false∧k.1.idx=1)
    (order:Consecutive 1 (ks.map Prod.fst)):
    ∃ n'≤n,ScanKey (probeSeed t) ks n':=by
  cases g with
  | nil d => have no:=d.2.2.2;rw [hn] at no;contradiction
  | @cons t r p ks m legal tail =>
    have ⟨hr,hi⟩:=first (key r p) (by simp)
    change r.realHole=false at hr
    change r.idx=1 at hi
    change Consecutive 1 (r::ks.map Prod.fst) at order
    have ord:Consecutive 2 (ks.map Prod.fst):=(consecutive_cons.mp order).2
    have new:=first_forward_legal legal hn hr hi
    have eq:=first_forward_out legal hn hr hi
    have fee:=first_forward_fee legal hn hr hi
    obtain ⟨run,ce⟩:=shifted_key tail
    by_cases hG:p.give=0
    · have hn':(shiftedOut r t p).need=true:=by
        unfold shiftedOut
        split <;> simp [absorbOne,Scan.out,hn,hG]
      obtain ⟨f,rf,le⟩:=scan_key_prepay run hn' (by decide:1<2) ord
      have c:=prepaid_cut (shiftedOut r t p)
      have eq':Scan.out r (probeSeed t) (firstPick r t p)=prepaid (shiftedOut r t p):=by
        simpa [firstResult,hG] using eq
      rw [←eq'] at rf c
      exact ⟨_,by omega,ScanKey.cons (p:=firstPick r t p) new rf⟩
    · have eq':Scan.out r (probeSeed t) (firstPick r t p)=shiftedOut r t p:=by
        simpa [firstResult,hG] using eq
      rw [←eq'] at run ce
      exact ⟨_,by omega,ScanKey.cons (p:=firstPick r t p) new run⟩

theorem keys_to_greedy {t:EntryState} {ks:List Key} {n:Nat}
    (g:ScanKey t ks n)
    (first:t.need=true→∀ k∈ks.head?,k.1.realHole=false∧k.1.idx=1)
    (order:Consecutive 1 (ks.map Prod.fst)):
    ∃ rs f,ChoiceGreedy (initial t) rs f∧keys rs=ks∧f≤n:=by
  cases hn:t.need
  · obtain ⟨rs,h,e⟩:=scan_key_norm g hn
    have a:Valid (norm t):=norm_valid t
    obtain ⟨f,le,r⟩:=choice_greedy_complete h a (choice_norm_dom _)
    exact ⟨rs,f,by simpa [initial,hn] using r,e,le⟩
  · obtain ⟨n',le,g'⟩:=probe_key_forward g hn (first hn) order
    obtain ⟨rs,h,e⟩:=scan_key_norm g' (by simp [probeSeed])
    have a:=norm_valid (probeSeed t)
    obtain ⟨f,fl,r⟩:=choice_greedy_complete h a (choice_norm_dom _)
    exact ⟨rs,f,by simpa [initial,hn] using r,e,by omega⟩

#print axioms replay_key_run
#print axioms scan_key_norm
#print axioms absorb_key
#print axioms scan_key_prepay
#print axioms probe_key_forward
#print axioms keys_to_greedy
end TeachingReplayKeys
