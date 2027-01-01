import AFSaturation
import AFZeroLock
namespace AFGlobal
open P2775Temporal P2775Staged P2775Concrete P2775Tree
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFShort (stock weight)
open AFSaturation
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut
def PhysicalOpt (T:RootedTree) (s:Nat) (A:Holes) (budget:Nat):Prop:=
  ∀ n,SolvesWithin T ⟨s,A⟩ n→budget≤n

-- Physical optimality excludes any strict continuation exchange retired
-- from a safe (real, nonprotected) inherited token at a window entrance.
theorem global_window_optimal {T:RootedTree} {s p f:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (t:EntryState) (off:ArithmeticOffer T s A t p)
    {u:State} {pre:List Raw} {post:List Layer} {a b:Int}
    (hrows:rows T s A=pre.map Raw.r++post)
    (h:RawTrace (P2775Temporal.AFBridge.initial t) pre u a)
    (opt:PhysicalOpt T s A (p+f+T.dep s))
    (hf:a+b=(f:Int)):
    ∃ age:AFAge.Age,AFAge.ageValid age u ∧ stock u-AFAge.ageTotal age≤2 ∧
      (∀ k e,AFAge.present age k→Run (AFAge.reduce u k) post e→b≤e) := by
  have hb: t.b≤0:=(offer_flags off).1
  obtain ⟨age,hs⟩:=safe_trace_exists h true (entrySafe t)
  obtain ⟨hv,hbound⟩:=safe_trace_bound hs (entry_safe_bound t hb).1
  have hbound':stock u-AFAge.ageTotal age≤2:=by have h1:=(entry_safe_bound t hb).2;omega
  refine ⟨age,hv,hbound',?_⟩
  intro k e hk hrun
  by_cases he:b≤e
  · exact he
  · obtain ⟨n,hn,hlt⟩:=physical_replacement_improves (f:=f) vs ns va ha t off hrows h k
      ⟨age,hs,hk⟩ hrun (by omega)
    have ho:=opt n hn
    omega

-- Complete saturation exchange with all three possibilities: a later
-- original parking, a surviving old locked source, or a surviving
-- immediate source and active next-station repair.
theorem missing_release_window_before_station {t u:State} {rs tail:List Raw} {q:Raw} {c:Int}
    (h:RawTrace t (rs++q::tail) u c) (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (hp:stock t-AFAge.ageTotal age≤2)
    (large:4+3*(weight (rs++q::tail):Int)<stock u)
    (old:6≤rs.length) (hy:q.p.y<1+q.p.stop) (ht:q.r.terminal=false)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r u p x) (post:Run (out r u p x) rest d)
    (hl:1≤u.l) (hc:1≤r.canStop) (hn:r.terminal=false) (hg:x=greedy r u p):
    ∃ k e,AFAge.present age k∧Run (AFAge.reduce t k)
      ((rs++q::tail).map Raw.r++r::rest) e ∧
      e<c+(fee r p x:Int)+cut (out r u p x)+d := by
  by_cases hpark:∃ w∈tail,w.p.stop=1
  · obtain ⟨k,e,hk,hnew,hcost⟩:=missing_release_safe_later_park h age hv hp hy ht hpark (by omega)
    have hfinal:=AFShort.rawTrace_append_run hnew (Run.cons g post)
    refine ⟨k,e+((fee r p x:Int)+cut (out r u p x)+d),hk,?_,?_⟩
    · simpa [List.map_append] using hfinal
    · omega
  · have hnone:∀ w∈tail,w.p.stop=0:=by
      intro w hw
      have hbit:=AFShort.trace_bit h w (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr hw))))
      by_cases hs:w.p.stop=1
      · exact False.elim (hpark ⟨w,hw,hs⟩)
      · omega
    let qa:=AFAge.ageFold (rs++q::tail) age
    have hq:=AFAge.age_fold_valid h age hv
    have hbound:=inherited_safe_bound h age hv hp
    by_cases hlock:AFAge.present qa true
    · obtain ⟨k,e,hk,hnew,hcost⟩:=replace_safe_missing_release h age hv hy ht true hlock
      rw [typeFold_locked_no_park tail hnone,AFAge.add_reduce_cancel] at hnew
      have hfinal:=AFShort.rawTrace_append_run hnew (Run.cons g post)
      refine ⟨k,e+((fee r p x:Int)+cut (out r u p x)+d),hk,?_,?_⟩
      · simpa [List.map_append] using hfinal
      · omega
    · have hq0:qa.l=0:=by
        change ¬0<qa.l at hlock
        change AFAge.ageValid qa u at hq
        have hh:=hq.2.1
        omega
      have ha:3≤u.a:=by
        change stock u-AFAge.ageTotal qa≤_ at hbound
        unfold AFAge.ageTotal at hbound
        change AFAge.ageValid qa u at hq
        have hh:=hq.2.2.1
        omega
      have hsurvive:AFAge.present qa false:=by
        change stock u-AFAge.ageTotal qa≤_ at hbound
        unfold AFAge.ageTotal at hbound
        change 0<qa.a
        omega
      obtain ⟨k,e,hk,hnew,hcost⟩:=replace_safe_missing_release h age hv hy ht false hsurvive
      rw [typeFold_locked_no_park tail hnone,shifted_eq_add_reduce] at hnew
      obtain ⟨j,hfinal,hcst⟩:=recover_shift_at_station g post ha hl hc hn hg
      have hr:=AFShort.rawTrace_append_run hnew hfinal
      refine ⟨k,e+j,hk,?_,?_⟩
      · simpa [List.map_append] using hr
      · change j≤(fee r p x:Int)+cut (out r u p x)+d+4 at hcst
        omega

-- For a high window the endpoint cannot be terminal (or the terminal
-- immediately next), since each legal layer consumes at most two stock.
theorem high_cannot_finish {t u:State} {rs:List Raw} {c:Int}
    (h:RawTrace t rs u c) (finish:Finished u)
    (large:2*(rs.length:Int)<stock t):False := by
  have hx:stock u=0:=by obtain ⟨ha,hl,hb⟩:=finish;unfold stock;omega
  have hh:=(AFShort.trace_stock_bounds h).1
  omega

-- Zero-lock exclusion on a genuine seven-cut old interval. Last two rows
-- are explicit, so no assumption about the preceding parking / release is
-- required. These are exactly all three AF_PROOF §3 possibilities.
theorem zero_lock_window_before_station {t u:State} {rs:List Raw} {q₁ q₂:Raw} {c:Int}
    (h:RawTrace t (rs++[q₁,q₂]) u c) (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (hp:stock t-AFAge.ageTotal age≤2)
    (large:2+3*(weight (rs++[q₁,q₂]):Int)<stock u)
    (old:7≤(rs++[q₁,q₂]).length) (hz:u.l=0)
    (ht:q₁.r.terminal=false) (ht':q₂.r.terminal=false)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r u p x) (post:Run (out r u p x) rest d)
    (hc:1≤r.canStop) (hn:r.terminal=false) (hg:x=greedy r u p):
    ∃ k e,AFAge.present age k∧Run (AFAge.reduce t k)
      ((rs++[q₁,q₂]).map Raw.r++r::rest) e ∧
      e<c+(fee r p x:Int)+cut (out r u p x)+d := by
  have ha:3≤u.a:=by
    have hh:=AFShort.weight_ge_length (rs++[q₁,q₂])
    unfold stock at large
    omega
  have he:(rs++[q₁])++[q₂]=rs++[q₁,q₂]:=by simp [List.append_assoc]
  have hh:RawTrace t ((rs++[q₁])++[q₂]) u c:=by rw [he];exact h
  have hl:7≤((rs++[q₁])++[q₂]).length:=by rw [he];exact old
  have hlarge:2+3*(weight ((rs++[q₁])++[q₂]):Int)<stock u:=by rw [he];exact large
  by_cases hs:p.stop=1
  · have hn2:2≤(rs++[q₁]).length:=by simp at old ⊢;omega
    obtain ⟨k,e,hk,hnew,hcost⟩:=AFZero.zero_lock_window_parked hh age hv hlarge hp hz hn2 ht' g post hs ha
    rw [he] at hnew
    exact ⟨k,e,hk,hnew,hcost⟩
  · have hs0:p.stop=0:=by have hbit:=g.bit;omega
    by_cases hq:q₂.p.stop=1
    · obtain ⟨k,e,hk,hnew,hcost⟩:=AFZero.zero_lock_window_active_same hh age hv hlarge hp hz hl ht' hq g post hs0 hg ha hc hn
      rw [he] at hnew
      exact ⟨k,e,hk,hnew,hcost⟩
    · have hbit:=AFShort.trace_bit h q₂ (by simp)
      have hq0:q₂.p.stop=0:=by omega
      exact AFZero.zero_lock_window_active_distinct h age hv large hp hz old ht ht' hq0 g post hs0 hg ha hc hn

-- The real original globally optimal board and its actual entry offer imply
-- the local zero-lock bound. This is not an assumed abstract DP invariant.
theorem global_zero_lock {T:RootedTree} {s P f:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (t:EntryState) (off:ArithmeticOffer T s A t P)
    {v u:State} {pre rs:List Raw} {q₁ q₂:Raw} {a c:Int}
    (hpre:RawTrace (P2775Temporal.AFBridge.initial t) pre v a)
    (hwin:RawTrace v (rs++[q₁,q₂]) u c)
    (large:2+3*(weight (rs++[q₁,q₂]):Int)<stock u)
    (old:7≤(rs++[q₁,q₂]).length)
    (ht:q₁.r.terminal=false) (ht':q₂.r.terminal=false)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r u p x) (post:Run (out r u p x) rest d)
    (hc:1≤r.canStop) (hn:r.terminal=false) (hg:x=greedy r u p)
    (hrows:rows T s A=pre.map Raw.r++((rs++[q₁,q₂]).map Raw.r++r::rest))
    (opt:PhysicalOpt T s A (P+f+T.dep s))
    (hf:a+(c+(fee r p x:Int)+cut (out r u p x)+d)=(f:Int)):
    1≤u.l := by
  obtain ⟨age,hv,hbound,hopt⟩:=global_window_optimal vs ns va ha t off hrows hpre opt hf
  by_cases hz:u.l=0
  · obtain ⟨k,e,hk,hbetter,hless⟩:=zero_lock_window_before_station hwin age hv hbound large old hz ht ht' g post hc hn hg
    have hh:=hopt k e hk hbetter
    omega
  · have hv:=g.valid.2.1
    omega

-- In the corresponding real globally optimal high-stock window, with the
-- next station's nonzero lock established by global_zero_lock, all omitted
-- release choices at sufficiently distant layers are excluded.
theorem global_release_saturated {T:RootedTree} {s P f:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (t:EntryState) (off:ArithmeticOffer T s A t P)
    {v u:State} {pre rs tail:List Raw} {q:Raw} {a c:Int}
    (hpre:RawTrace (P2775Temporal.AFBridge.initial t) pre v a)
    (hwin:RawTrace v (rs++q::tail) u c)
    (large:4+3*(weight (rs++q::tail):Int)<stock u)
    (old:6≤rs.length) (ht:q.r.terminal=false)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r u p x) (post:Run (out r u p x) rest d)
    (hl:1≤u.l) (hc:1≤r.canStop) (hn:r.terminal=false) (hg:x=greedy r u p)
    (hrows:rows T s A=pre.map Raw.r++((rs++q::tail).map Raw.r++r::rest))
    (opt:PhysicalOpt T s A (P+f+T.dep s))
    (hf:a+(c+(fee r p x:Int)+cut (out r u p x)+d)=(f:Int)):
    q.p.y=1+q.p.stop := by
  obtain ⟨age,hv,hbound,hopt⟩:=global_window_optimal vs ns va ha t off hrows hpre opt hf
  obtain ⟨mid,ca,cb,hfr,hba,hfee⟩:=AFSelection.Actual.raw_split hwin
  cases hba with
  | @cons _ _ _ _ nn gq htail=>
    have hy:=gq.release
    by_cases he:q.p.y=1+q.p.stop
    · exact he
    · have hsmall:q.p.y<1+q.p.stop:=by omega
      obtain ⟨k,e,hk,hbetter,hless⟩:=missing_release_window_before_station hwin age hv hbound large old hsmall ht g post hl hc hn hg
      have hh:=hopt k e hk hbetter
      omega

-- The actual high-unit threshold implies both strict survivor inequalities
-- after all rows up to the following station's entrance.
theorem high_window_survivors {v u:State} {rs:List Raw} {c:Int}
    (h:RawTrace v rs u c) (S:Nat) (hw:weight rs≤S)
    (high:8*(1+(S:Int))<stock v):
    4+3*(weight rs:Int)<stock u := by
  have hs:=AFShort.high_later h S hw high
  omega

theorem weight_append (rs ps:List Raw):weight (rs++ps)=weight rs+weight ps := by
  induction rs with
  | nil=>simp [AFShort.weight]
  | cons r rs ih=>simp [AFShort.weight,ih,Nat.add_assoc]

-- Code AF.cpp:459--471 assigns w=length+number(side) and T=8*(1+sum
-- of previous 8+current units). The designated high state may lie inside
-- the window, not necessarily at its left endpoint. The 2-per-layer lower
-- bound suffices for its right endpoint.
theorem high_window_survivors_at_cut {v w u:State} {rs ps:List Raw} {c d:Int}
    (h₁:RawTrace v rs w c) (h₂:RawTrace w ps u d) (S:Nat)
    (hw:weight (rs++ps)≤S) (high:8*(1+(S:Int))<stock w):
    4+3*(weight (rs++ps):Int)<stock u := by
  have hs:=(AFShort.trace_stock_bounds h₂).1
  have hl:=AFShort.weight_ge_length ps
  rw [weight_append] at hw ⊢
  omega

theorem split_last_two (rs:List Raw) (h:2≤rs.length):
    ∃ ps q₁ q₂,rs=ps++[q₁,q₂] := by
  cases hr:rs.reverse with
  | nil=>
    have hh:rs.reverse.length=0:=by rw [hr];rfl
    rw [List.length_reverse] at hh
    omega
  | cons q₂ tail=>
    cases ht:tail with
    | nil=>
      have hh:rs.reverse.length=1:=by rw [hr,ht];rfl
      rw [List.length_reverse] at hh
      omega
    | cons q₁ rev=>
      have hh:=congrArg List.reverse hr
      rw [ht] at hh
      simp [List.reverse_cons,List.append_assoc] at hh
      exact ⟨rev.reverse,q₁,q₂,hh⟩

-- Uniform composition: no nonzero-lock premise. The entire real window
-- shares the next station, and the last two rows can always be supplied
-- by split_last_two. Their nonterminality is a plain main-road row fact.
theorem global_release_saturated_with_zero {T:RootedTree} {s P f:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (t:EntryState) (off:ArithmeticOffer T s A t P)
    {v u:State} {pre rs tail:List Raw} {q:Raw} {a c:Int}
    (hpre:RawTrace (P2775Temporal.AFBridge.initial t) pre v a)
    (hwin:RawTrace v (rs++q::tail) u c)
    (large:4+3*(weight (rs++q::tail):Int)<stock u)
    (old:6≤rs.length)
    (nonterminal:∀ w∈(rs++q::tail),w.r.terminal=false)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r u p x) (post:Run (out r u p x) rest d)
    (hc:1≤r.canStop) (hn:r.terminal=false) (hg:x=greedy r u p)
    (hrows:rows T s A=pre.map Raw.r++((rs++q::tail).map Raw.r++r::rest))
    (opt:PhysicalOpt T s A (P+f+T.dep s))
    (hf:a+(c+(fee r p x:Int)+cut (out r u p x)+d)=(f:Int)):
    q.p.y=1+q.p.stop := by
  have hlen:7≤(rs++q::tail).length:=by simp;omega
  obtain ⟨xs,q₁,q₂,he⟩:=split_last_two (rs++q::tail) (by omega)
  have hwin':RawTrace v (xs++[q₁,q₂]) u c:=by rw [←he];exact hwin
  have hbig:2+3*(weight (xs++[q₁,q₂]):Int)<stock u:=by rw [←he];omega
  have hlen':7≤(xs++[q₁,q₂]).length:=by rw [←he];exact hlen
  have ht₁:q₁.r.terminal=false:=nonterminal q₁ (by rw [he];simp)
  have ht₂:q₂.r.terminal=false:=nonterminal q₂ (by rw [he];simp)
  have hrows':rows T s A=pre.map Raw.r++((xs++[q₁,q₂]).map Raw.r++r::rest):=by rw [←he];exact hrows
  have hzero:=global_zero_lock vs ns va ha t off hpre hwin' hbig hlen' ht₁ ht₂ g post hc hn hg hrows' opt hf
  exact global_release_saturated vs ns va ha t off hpre hwin large old
    (nonterminal q (by simp)) g post hzero hc hn hg hrows opt hf

end AFGlobal
#print axioms AFGlobal.global_window_optimal
#print axioms AFGlobal.missing_release_window_before_station
#print axioms AFGlobal.high_cannot_finish

#print axioms AFGlobal.zero_lock_window_before_station
#print axioms AFGlobal.global_zero_lock
#print axioms AFGlobal.global_release_saturated
#print axioms AFGlobal.high_window_survivors
#print axioms AFGlobal.weight_append
#print axioms AFGlobal.high_window_survivors_at_cut
#print axioms AFGlobal.split_last_two
#print axioms AFGlobal.global_release_saturated_with_zero
