import AFSaturation
namespace AFZero
open P2775Temporal P2775Staged P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFShort (stock weight)
open AFSaturation
abbrev out := P2775Temporal.AFBridge.out
abbrev cut := P2775Temporal.AFBridge.cut
theorem release_zero_fee (r:Layer) (p:Pick) (x:Int) (hy:p.y=0):
    fee r (AFAge.moreRelease p) x=fee r p x := by simp [fee,AFAge.moreRelease,hy]

theorem raw_nil_result {t u:State} {c:Int} (h:RawTrace t [] u c):t=u∧c=0:=by cases h;exact ⟨rfl,rfl⟩

theorem add_twice (t:State):AFAge.add (AFAge.add (AFAge.reduce t false) true) true=shifted t 2:=by
  apply AFStation.state_ext <;> simp [AFAge.add,AFAge.reduce,shifted] <;> omega

theorem add_release_one {r:Raw} {t:State} (g:LegalAF r.r t r.p r.x)
    (hy:r.p.y=0) (ht:r.r.terminal=false):
    LegalAF r.r t (AFAge.moreRelease r.p) r.x∧
    out r.r t (AFAge.moreRelease r.p) r.x=AFAge.add (out r.r t r.p r.x) true ∧
    fee r.r (AFAge.moreRelease r.p) r.x=fee r.r r.p r.x := by
  obtain ⟨gn,he,_⟩:=AFAge.release_plus g (by omega) ht
  exact ⟨gn,AFAge.add_inverse_reduce _ _ true he,release_zero_fee _ _ _ hy⟩

-- Two omitted releases at the immediately preceding parked layer.
theorem two_recent_same {t u:State} {rs:List Raw} {q:Raw} {c:Int}
    (h:RawTrace t (rs++[q]) u c) (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (hy:q.p.y=0) (hs:q.p.stop=1) (ht:q.r.terminal=false)
    (hold:AFAge.present (AFAge.ageFold (rs++[q]) age) false):
    ∃ k d,AFAge.present age k∧
      RawTrace (AFAge.reduce t k)
       (rs++[⟨q.r,AFAge.moreRelease (AFAge.moreRelease q.p),q.x⟩]) (shifted u 2) d∧
      d≤c-((rs.length:Int)+1)+3 := by
  obtain ⟨k,hk,hr⟩:=AFAge.old_removal_trace h age hv false hold
  obtain ⟨mid,a,b,hpre,hpost,hfee⟩:=AFSelection.Actual.raw_split hr
  cases hpost with
  | @cons _ _ _ _ n g hnil=>
    obtain ⟨hend,hn0⟩:=raw_nil_result hnil
    subst n
    change out q.r mid q.p q.x=AFAge.reduce u false at hend
    obtain ⟨gn,he,hf⟩:=add_release_one g hy ht
    have hy':(AFAge.moreRelease q.p).y<1+(AFAge.moreRelease q.p).stop:=by simp [AFAge.moreRelease,hy,hs]
    obtain ⟨gn',he',hf'⟩:=AFAge.release_plus gn hy' ht
    let p':Pick:=AFAge.moreRelease (AFAge.moreRelease q.p)
    have hfin:out q.r mid p' q.x=shifted u 2:=by
      have ha:=AFAge.add_inverse_reduce _ _ true he'
      change out q.r mid p' q.x=AFAge.add (out q.r mid (AFAge.moreRelease q.p) q.x) true at ha
      rw [ha,he,hend,add_twice]
    have hcut:cut (out q.r mid p' q.x)=cut (out q.r mid q.p q.x)+2:=by
      have h1:=AFAge.cut_added (out q.r mid q.p q.x) true
      have h2:=AFAge.cut_added (out q.r mid (AFAge.moreRelease q.p) q.x) true
      rw [←he] at h1
      have he2:=AFAge.add_inverse_reduce _ _ true he'
      rw [←he2] at h2
      change cut (out q.r mid p' q.x)=cut (out q.r mid (AFAge.moreRelease q.p) q.x)+1 at h2
      change cut (out q.r mid (AFAge.moreRelease q.p) q.x)=cut (out q.r mid q.p q.x)+1 at h1
      omega
    let q':Raw:=⟨q.r,p',q.x⟩
    have hsuf:RawTrace mid [q'] (shifted u 2) ((fee q.r p' q.x:Int)+cut (out q.r mid p' q.x)):=by
      have hn:RawTrace (out q.r mid p' q.x) [] (shifted u 2) 0:=by rw [hfin];exact .nil _
      have hh:=@RawTrace.cons mid q' [] _ 0 gn' hn
      simpa [Int.add_zero] using hh
    refine ⟨k,_,hk,AFShort.rawTrace_append hpre hsuf,?_⟩
    simp only [List.length_append,List.length_singleton,Int.natCast_add,Int.natCast_one] at hfee
    change c-((rs.length:Int)+1)=a+((fee q.r q.p q.x:Int)+cut (out q.r mid q.p q.x)+0) at hfee
    change (fee q.r p' q.x:Int)≤(fee q.r (AFAge.moreRelease q.p) q.x:Int)+1 at hf'
    change a+((fee q.r p' q.x:Int)+cut (out q.r mid p' q.x))≤_
    omega

-- At zero-lock state, the last layer must have omitted its release;
-- if it did not park, the previous layer also omitted its release.
theorem two_missing_when_no_park {t:State} {p q:Raw}
    (gp:LegalAF p.r t p.p p.x)
    (gq:LegalAF q.r (out p.r t p.p p.x) q.p q.x)
    (hs:q.p.stop=0) (hz:(out q.r (out p.r t p.p p.x) q.p q.x).l=0):
    p.p.y=0∧q.p.y=0 := by
  obtain ⟨hy,hz'⟩:=zero_lock_missing gq hz
  have h0:(out p.r t p.p p.x).l=0:=by rcases hz' with h|h <;> omega
  exact ⟨(zero_lock_missing gp h0).1,hy⟩

theorem add_locked_no_park {r:Raw} {t:State} (g:LegalAF r.r t r.p r.x)
    (hs:r.p.stop=0):
    LegalAF r.r (AFAge.add t true) r.p r.x∧
    out r.r (AFAge.add t true) r.p r.x=AFAge.add (out r.r t r.p r.x) true := by
  obtain ⟨gn,he⟩:=AFAge.add_step r t true g
  refine ⟨gn,?_⟩
  simpa [AFAge.nextType,hs] using he

-- Two distinct preceding layers, last one did not park.
theorem two_recent_distinct {t u:State} {rs:List Raw} {p q:Raw} {c:Int}
    (h:RawTrace t (rs++[p,q]) u c) (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (hy:p.p.y=0) (hy':q.p.y=0) (hs:q.p.stop=0)
    (hp:p.r.terminal=false) (hq:q.r.terminal=false)
    (hold:AFAge.present (AFAge.ageFold (rs++[p,q]) age) false):
    ∃ k d,AFAge.present age k∧
      RawTrace (AFAge.reduce t k)
       (rs++[⟨p.r,AFAge.moreRelease p.p,p.x⟩,⟨q.r,AFAge.moreRelease q.p,q.x⟩])
       (shifted u 2) d ∧ d≤c-((rs.length:Int)+2)+3 := by
  obtain ⟨k,hk,hr⟩:=AFAge.old_removal_trace h age hv false hold
  obtain ⟨mid,a,b,hpre,hpost,hfee⟩:=AFSelection.Actual.raw_split hr
  cases hpost with
  | @cons _ _ _ _ n g htail=>
    cases htail with
    | @cons _ _ _ _ m gq hnil=>
      obtain ⟨hend,hm0⟩:=raw_nil_result hnil
      subst m
      change out q.r (out p.r mid p.p p.x) q.p q.x=AFAge.reduce u false at hend
      obtain ⟨gp',he,hf⟩:=add_release_one g hy hp
      obtain ⟨gqa,heqa⟩:=add_locked_no_park gq hs
      change LegalAF q.r (AFAge.add (out p.r mid p.p p.x) true) q.p q.x at gqa
      change out q.r (AFAge.add (out p.r mid p.p p.x) true) q.p q.x=
        AFAge.add (out q.r (out p.r mid p.p p.x) q.p q.x) true at heqa
      rw [←he] at gqa heqa
      obtain ⟨gq',heq,hfq⟩:=add_release_one gqa hy' hq
      have hfin:out q.r (out p.r mid (AFAge.moreRelease p.p) p.x) (AFAge.moreRelease q.p) q.x=shifted u 2:=by
        rw [heq,heqa,hend,add_twice]
      have hcutp:cut (out p.r mid (AFAge.moreRelease p.p) p.x)=cut (out p.r mid p.p p.x)+1:=by
        have h:=AFAge.cut_added (out p.r mid p.p p.x) true
        rw [←he] at h
        exact h
      have hcutq:cut (out q.r (out p.r mid (AFAge.moreRelease p.p) p.x) (AFAge.moreRelease q.p) q.x)=
          cut (out q.r (out p.r mid p.p p.x) q.p q.x)+2:=by
        rw [heq,heqa]
        have h1:=AFAge.cut_added (out q.r (out p.r mid p.p p.x) q.p q.x) true
        have h2:=AFAge.cut_added (AFAge.add (out q.r (out p.r mid p.p p.x) q.p q.x) true) true
        change cut (AFAge.add (out q.r (out p.r mid p.p p.x) q.p q.x) true)=cut (out q.r (out p.r mid p.p p.x) q.p q.x)+1 at h1
        change cut (AFAge.add (AFAge.add (out q.r (out p.r mid p.p p.x) q.p q.x) true) true)=cut (AFAge.add (out q.r (out p.r mid p.p p.x) q.p q.x) true)+1 at h2
        omega
      let p':Raw:=⟨p.r,AFAge.moreRelease p.p,p.x⟩
      let q':Raw:=⟨q.r,AFAge.moreRelease q.p,q.x⟩
      have hn:RawTrace (out q.r (out p.r mid p'.p p.x) q'.p q.x) [] (shifted u 2) 0:=by rw [show out q.r (out p.r mid p'.p p.x) q'.p q.x=shifted u 2 from hfin];exact .nil _
      have htail':= @RawTrace.cons (out p.r mid p'.p p.x) q' [] _ 0 gq' hn
      have hpost':= @RawTrace.cons mid p' [q'] _ _ gp' htail'
      refine ⟨k,_,hk,AFShort.rawTrace_append hpre hpost',?_⟩
      simp only [List.length_append,show ([p,q]:List Raw).length=2 from rfl,Int.natCast_add] at hfee
      change c-((rs.length:Int)+2)=a+((fee p.r p.p p.x:Int)+cut (out p.r mid p.p p.x)+
        ((fee q.r q.p q.x:Int)+cut (out q.r (out p.r mid p.p p.x) q.p q.x)+0)) at hfee
      change a+((fee p.r p'.p p.x:Int)+cut (out p.r mid p'.p p.x)+
        ((fee q.r q'.p q.x:Int)+cut (out q.r (out p.r mid p'.p p.x) q'.p q.x)+0))≤_
      dsimp [p',q']
      omega

theorem recover_zero_park {r:Layer} {u:State} {p:Pick} {x:Int} {rest:List Layer} {c:Int}
    (g:LegalAF r u p x) (tail:Run (out r u p x) rest c)
    (hs:p.stop=1) (ha:3≤u.a) (hl:u.l=0):
    Run (shifted u 1) (r::rest) ((fee r p x:Int)+cut (out r u p x)+c) := by
  obtain ⟨gn,he⟩:=zero_lock_parked g hs ha hl
  change out r (shifted u 1) p x=out r u p x at he
  have ht:Run (out r (shifted u 1) p x) rest c:=by rw [he];exact tail
  have hh:=Run.cons gn ht
  change Run (shifted u 1) (r::rest) ((fee r p x:Int)+cut (out r (shifted u 1) p x)+c) at hh
  rwa [he] at hh

theorem recover_zero_active {r:Layer} {u:State} {p:Pick} {x:Int} {rest:List Layer} {c:Int}
    (g:LegalAF r u p x) (tail:Run (out r u p x) rest c)
    (hs:p.stop=0) (hx:x=greedy r u p) (ha:3≤u.a) (hl:u.l=0)
    (hc:1≤r.canStop) (ht:r.terminal=false):
    ∃ d,Run (shifted u 2) (r::rest) d ∧ d≤(fee r p x:Int)+cut (out r u p x)+c+3 := by
  have hx':x=1:=by rw [hx];simp [greedy,hs];omega
  obtain ⟨gn,he,hfee⟩:=zero_lock_active g hs hx' ha hl hc ht
  change out r (shifted u 2) (samePark p) 2=out r u p x at he
  have ht':Run (out r (shifted u 2) (samePark p) 2) rest c:=by rw [he];exact tail
  refine ⟨_,.cons gn ht',?_⟩
  change (fee r (samePark p) 2:Int)+cut (out r (shifted u 2) (samePark p) 2)+c≤_
  rw [he]
  omega

-- Abstract continuation improvement at a true zero-lock station with a
-- sufficiently old safe survivor. The premise is only an actual raw
-- prefix; all spent/released picks are explicit.
theorem zero_lock_window_parked {t u:State} {rs:List Raw} {q:Raw} {c:Int}
    (h:RawTrace t (rs++[q]) u c) (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (large:2+3*(weight (rs++[q]):Int)<stock u)
    (hp:stock t-AFAge.ageTotal age≤2) (hz:u.l=0)
    (hold:2≤rs.length) (ht:q.r.terminal=false)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r u p x) (tail:Run (out r u p x) rest d) (hs:p.stop=1) (ha:3≤u.a):
    ∃ k e,AFAge.present age k ∧ Run (AFAge.reduce t k)
      ((rs++[q]).map Raw.r++r::rest) e ∧ e<c+(fee r p x:Int)+cut (out r u p x)+d := by
  have hh:2+3*(weight (rs++[q]):Int)<u.a:=by unfold stock at large;omega
  have survivor:=older_safe_immediate h age hv hp hh
  obtain ⟨mid,a,b,hpre,hpost,hfee⟩:=AFSelection.Actual.raw_split h
  cases hpost with
  | @cons _ _ _ _ n gq hnil=>
    obtain ⟨he,hn⟩:=raw_nil_result hnil
    change out q.r mid q.p q.x=u at he
    have hy:q.p.y=0:=(zero_lock_missing gq (by change (out q.r mid q.p q.x).l=0; rw [he];exact hz)).1
    have hy':q.p.y<1+q.p.stop:=by omega
    have hh:RawTrace t (rs++q::[]) u c:=h
    obtain ⟨k,e,hk,hnew,hle⟩:=replace_safe_missing_release hh age hv hy' ht false survivor
    change RawTrace (AFAge.reduce t k) (rs++[⟨q.r,AFAge.moreRelease q.p,q.x⟩]) (shifted u 1) e at hnew
    have hr:=recover_zero_park g tail hs ha hz
    have hfinal:=AFShort.rawTrace_append_run hnew hr
    refine ⟨k,e+((fee r p x:Int)+cut (out r u p x)+d),hk,?_,?_⟩
    · simpa [List.map_append] using hfinal
    · omega

theorem zero_lock_window_active_same {t u:State} {rs:List Raw} {q:Raw} {c:Int}
    (h:RawTrace t (rs++[q]) u c) (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (large:2+3*(weight (rs++[q]):Int)<stock u)
    (hp:stock t-AFAge.ageTotal age≤2) (hz:u.l=0)
    (old:7≤(rs++[q]).length) (ht:q.r.terminal=false) (hsq:q.p.stop=1)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r u p x) (tail:Run (out r u p x) rest d)
    (hs:p.stop=0) (hx:x=greedy r u p) (ha:3≤u.a) (hc:1≤r.canStop) (hn:r.terminal=false):
    ∃ k e,AFAge.present age k ∧ Run (AFAge.reduce t k)
      ((rs++[q]).map Raw.r++r::rest) e ∧ e<c+(fee r p x:Int)+cut (out r u p x)+d := by
  have hh:2+3*(weight (rs++[q]):Int)<u.a:=by unfold stock at large;omega
  have survivor:=older_safe_immediate h age hv hp hh
  obtain ⟨mid,a,b,hpre,hpost,hfee⟩:=AFSelection.Actual.raw_split h
  cases hpost with
  | @cons _ _ _ _ n gq hnil=>
    obtain ⟨he,hn0⟩:=raw_nil_result hnil
    change out q.r mid q.p q.x=u at he
    have hy:q.p.y=0:=(zero_lock_missing gq (by change (out q.r mid q.p q.x).l=0; rw [he];exact hz)).1
    obtain ⟨k,e,hk,hnew,hle⟩:=two_recent_same h age hv hy hsq ht survivor
    obtain ⟨j,hfinal,hcost⟩:=recover_zero_active g tail hs hx ha hz hc hn
    have hh:=AFShort.rawTrace_append_run hnew hfinal
    refine ⟨k,e+j,hk,?_,?_⟩
    · simpa [List.map_append] using hh
    · simp at old
      omega

theorem zero_lock_window_active_distinct {t u:State} {rs:List Raw} {q₁ q₂:Raw} {c:Int}
    (h:RawTrace t (rs++[q₁,q₂]) u c) (age:AFAge.Age) (hv:AFAge.ageValid age t)
    (large:2+3*(weight (rs++[q₁,q₂]):Int)<stock u)
    (hp:stock t-AFAge.ageTotal age≤2) (hz:u.l=0)
    (old:7≤(rs++[q₁,q₂]).length) (ht:q₁.r.terminal=false) (ht':q₂.r.terminal=false)
    (hsq:q₂.p.stop=0)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r u p x) (tail:Run (out r u p x) rest d)
    (hs:p.stop=0) (hx:x=greedy r u p) (ha:3≤u.a) (hc:1≤r.canStop) (hn:r.terminal=false):
    ∃ k e,AFAge.present age k ∧ Run (AFAge.reduce t k)
      ((rs++[q₁,q₂]).map Raw.r++r::rest) e ∧ e<c+(fee r p x:Int)+cut (out r u p x)+d := by
  have hh:2+3*(weight (rs++[q₁,q₂]):Int)<u.a:=by unfold stock at large;omega
  have survivor:=older_safe_immediate h age hv hp hh
  obtain ⟨mid,a,b,hpre,hpost,hfee⟩:=AFSelection.Actual.raw_split h
  cases hpost with
  | @cons _ _ _ _ n gp htail=>
    cases htail with
    | @cons _ _ _ _ m gq hnil=>
      obtain ⟨he,hn0⟩:=raw_nil_result hnil
      change out q₂.r (out q₁.r mid q₁.p q₁.x) q₂.p q₂.x=u at he
      obtain ⟨hy,hy'⟩:=two_missing_when_no_park gp gq hsq (by rw [he];exact hz)
      obtain ⟨k,e,hk,hnew,hle⟩:=two_recent_distinct h age hv hy hy' hsq ht ht' survivor
      obtain ⟨j,hfinal,hcost⟩:=recover_zero_active g tail hs hx ha hz hc hn
      have hh:=AFShort.rawTrace_append_run hnew hfinal
      refine ⟨k,e+j,hk,?_,?_⟩
      · simpa [List.map_append] using hh
      · simp at old
        omega
end AFZero
#print axioms AFZero.release_zero_fee
#print axioms AFZero.add_twice
#print axioms AFZero.add_release_one
#print axioms AFZero.two_recent_same
#print axioms AFZero.two_missing_when_no_park

#print axioms AFZero.add_locked_no_park
#print axioms AFZero.two_recent_distinct

#print axioms AFZero.recover_zero_park
#print axioms AFZero.recover_zero_active
#print axioms AFZero.zero_lock_window_parked
#print axioms AFZero.zero_lock_window_active_same
#print axioms AFZero.zero_lock_window_active_distinct
