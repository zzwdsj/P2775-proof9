import AFZeroSmall
namespace AFShort
open P2775Temporal.Scan
open P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)

theorem forced_step_any {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:p.stop=0) (hc:1≤r.canStop) (ht:r.terminal=false)
    (hl:1≤t.l) :
    let o:=out r t p x
    let n:=out r t (forcedPick p) (forcedSpend t)
    Valid n ∧ net n=net o ∧ stock t-2≤n.a ∧ n.l≤o.l ∧
    (if 2≤t.a then n.b≤o.b else n.b≤o.b+1) ∧
    (fee r (forcedPick p) (forcedSpend t):Int)≤(fee r p x:Int)+4 ∧
    cut n≤cut o+2 := by
  have gn:=forced_legal g hs hc ht
  have hn:=out_valid gn
  let o:=out r t p x
  let n:=out r t (forcedPick p) (forcedSpend t)
  have he:=step_net r t p x g
  have he':=step_net r t (forcedPick p) (forcedSpend t) gn
  have hX:x≤min t.a 1:=by have :=g.available;have :=g.use;omega
  have ha:0≤t.a:=g.valid.1
  have hnet:net n=net o:=by
    change net n=_ at he'
    change net o=_ at he
    simp [forcedPick,demand,supply,hs] at he' he
    omega
  have hna:stock t-2≤n.a:=(step_a_lower r t (forcedPick p) (forcedSpend t) gn).2 rfl
  have hnl:n.l≤o.l:=by
    simp [o,n,out,P2775Temporal.AFBridge.out,forcedPick,hs]
    omega
  have hb0:o.b=max 0 (-(balance r t p x)):=rfl
  have hb1:n.b=max 0 (-(balance r t (forcedPick p) (forcedSpend t))):=rfl
  have hbal:balance r t (forcedPick p) (forcedSpend t)= balance r t p x-1+forcedSpend t-x:=by
    unfold balance forcedPick; simp [hs];omega
  have hB:(if 2≤t.a then n.b≤o.b else n.b≤o.b+1) := by
    by_cases h2:2≤t.a
    · have hf:forcedSpend t=2:=by unfold forcedSpend;omega
      simp only [h2,if_true,hb0,hb1]
      omega
    · have hf:forcedSpend t=t.a:=by unfold forcedSpend;omega
      simp only [h2,if_false,hb0,hb1]
      omega
  have hbb:n.b≤o.b+1:=by split at hB <;> omega
  have hcn:=cut_net n
  have hco:=cut_net o
  change Valid n ∧ net n=net o ∧ stock t-2≤n.a ∧ n.l≤o.l ∧ (if 2≤t.a then n.b≤o.b else n.b≤o.b+1) ∧ _ ∧ cut n≤cut o+2
  exact ⟨hn,hnet,hna,hnl,hB,forced_fee g hs,by omega⟩



theorem forced_high_dom_any {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:p.stop=0) (hc:1≤r.canStop) (ht:r.terminal=false)
    (hl:1≤t.l) (ha:2≤t.a):
    Dom (out r t (forcedPick p) (forcedSpend t)) (out r t p x) := by
  have hh:=forced_step_any g hs hc ht hl
  simp only [ha,if_true] at hh
  exact ⟨by omega,hh.2.2.2.1,hh.2.1⟩

-- When the earliest candidate station has only 0/1 immediate tokens,
-- the extra debt of forcing a park disappears after the next ordinary
-- layer. No hypothetical earlier source identity is used.

theorem forced_low_next_dom_any
    {r r':Layer} {t:State} {p p':Pick} {x x':Int}
    (g:LegalAF r t p x) (g':LegalAF r' (out r t p x) p' x')
    (hs:p.stop=0) (hs':p'.stop=0) (hc:1≤r.canStop) (ht:r.terminal=false)
    (hl:1≤t.l) (ha:t.a≤1) :
    let o:=out r t p x
    let n:=out r t (forcedPick p) (forcedSpend t)
    let oo:=out r' o p' x'
    let nn:=out r' n p' (demand p')
    1≤n.a→ LegalAF r' n p' (demand p') ∧ Dom nn oo := by
  let o:=out r t p x
  let n:=out r t (forcedPick p) (forcedSpend t)
  let oo:=out r' o p' x'
  let nn:=out r' n p' (demand p')
  change 1≤n.a→LegalAF r' n p' (demand p') ∧ Dom nn oo
  intro hna
  have hh:=forced_step_any g hs hc ht hl
  change Valid n∧net n=net o∧stock t-2≤n.a∧n.l≤o.l∧_ at hh
  have gn':LegalAF r' n p' (demand p'):=copy_legal g' hh.1
    (by unfold demand;simp [hs']) (by unfold demand;simp [hs'];omega) (by omega)
  have hnnet:=copy_net g' gn' hh.2.1
  have hnl:=copy_lock (r:=r') (p:=p') (x:=x') (x':=demand p') hh.2.2.2.1
  have hga:=g.valid.1
  have hF:forcedSpend t=t.a:=by unfold forcedSpend;omega
  have hnb:n.b=max 0 (t.b+2-t.a-supply r p):=by
    change max 0 (-(balance r t (forcedPick p) (forcedSpend t)))=_
    simp only [balance,forcedPick,hF,supply]
    omega
  have hnn:nn.b=max 0 (t.b+2-t.a-supply r p-supply r' p'):=by
    have he:nn.b=max 0 (n.b-supply r' p'):=full_debt
    rw [he,hnb]
    have hsup:0≤supply r' p':=by unfold supply;omega
    omega
  have ho1:=no_park_balance (r:=r) (t:=t) (p:=p) (x:=x) hs
  have ho2:=no_park_balance (r:=r') (t:=o) (p:=p') (x:=x') hs'
  change o.a-o.b=_ at ho1
  change oo.a-oo.b=_ at ho2
  have houv:=out_valid g'
  have hooa:0≤oo.a:=houv.1
  have hoob:0≤oo.b:=houv.2.2
  have hle:nn.b≤oo.b:=by omega
  exact ⟨gn',⟨hle,hnl,hnnet⟩⟩


#print axioms forced_step_any
#print axioms forced_high_dom_any
#print axioms forced_low_next_dom_any
theorem forced_prefix_any {t u:State} {q:Raw} {qs:List Raw} {c:Int}
    (h:RawTrace t (q::qs) u c)
    (hs:q.p.stop=0) (hc:1≤q.r.canStop) (ht:q.r.terminal=false)
    (hl:1≤t.l)
    (large:2*((q::qs).length:Int)≤stock t)
    (hn:0<qs.length∨2≤t.a)
    (nostop:∀ q∈qs,q.p.stop=0):
    ∃ ps w d,RawTrace t ps w d ∧ ps.map Raw.r=(q::qs).map Raw.r ∧
      Valid w ∧ Dom w u ∧ d≤c+6 ∧ stock t-2*((q::qs).length:Int)≤w.a := by
  cases h with
  | @cons _ _ _ _ cost g tail=>
    simp only [List.length_cons,Int.natCast_succ] at large
    let qnew:Raw:=⟨q.r,forcedPick q.p,forcedSpend t⟩
    let o:=out q.r t q.p q.x
    let n:=out q.r t qnew.p qnew.x
    have gn:LegalAF q.r t qnew.p qnew.x:=forced_legal g hs hc ht
    have hf:=forced_step_any g hs hc ht hl
    have hof: (fee q.r qnew.p qnew.x:Int)+cut n≤(fee q.r q.p q.x:Int)+cut o+6:=by
      have h1:=hf.2.2.2.2.2.1
      have h2:=hf.2.2.2.2.2.2
      change (fee q.r qnew.p qnew.x:Int)≤(fee q.r q.p q.x:Int)+4 at h1
      change cut n≤cut o+2 at h2
      omega
    have hvalid:Valid n:=hf.1
    have hna:stock t-2≤n.a:=hf.2.2.1
    have large':2*(qs.length:Int)≤n.a:=by omega
    by_cases h2:2≤t.a
    · have hd:Dom n o:=forced_high_dom_any g hs hc ht hl h2
      obtain ⟨ps,w,d,hp,hm,hv,hd',hprice,havail⟩:=full_nopark_trace tail n hvalid hd large' nostop
      refine ⟨qnew::ps,w,_,RawTrace.cons gn hp,by simp [qnew,hm],hv,hd',?_,?_⟩
      · change (fee q.r qnew.p qnew.x:Int)+cut n+d≤(fee q.r q.p q.x:Int)+cut o+cost+6
        omega
      · simp only [List.length_cons,Int.natCast_succ]
        omega
    · have hq:0<qs.length:=hn.resolve_right h2
      cases qs with
      | nil=>simp at hq
      | cons q' ps =>
        cases tail with
        | @cons _ _ _ _ m g' tail'=>
          have hz':q'.p.stop=0:=nostop q' (by simp)
          simp only [List.length_cons,Int.natCast_succ] at large'
          have hL:1≤n.a:=by omega
          have he:=forced_low_next_dom_any g g' hs hz' hc ht hl (by omega) hL
          let qnew':Raw:=⟨q'.r,q'.p,demand q'.p⟩
          let nn:=out q'.r n qnew'.p qnew'.x
          let oo:=out q'.r o q'.p q'.x
          have gnew':LegalAF q'.r n qnew'.p qnew'.x:=he.1
          have hdom':Dom nn oo:=he.2
          have hnn:Valid nn:=out_valid gnew'
          have hna':n.a-2≤nn.a:=(step_a_lower q'.r n qnew'.p qnew'.x gnew').1
          have hcost':cut nn≤cut oo:=dom_cut hdom'
          have hfee':fee q'.r qnew'.p qnew'.x=fee q'.r q'.p q'.x:=copy_fee_nopark hz'
          obtain ⟨pts,w,d,hr,hm,hv,hd',hprice,havail⟩:=
            full_nopark_trace tail' nn hnn hdom' (by omega)
              (fun p hp=>nostop p (List.mem_cons_of_mem _ hp))
          refine ⟨qnew::qnew'::pts,w,_,RawTrace.cons gn (RawTrace.cons gnew' hr),
            by simp [qnew,qnew',hm],hv,hd',?_,?_⟩
          · change (fee q.r qnew.p qnew.x:Int)+cut n+((fee q'.r qnew'.p qnew'.x:Int)+cut nn+d)≤
              (fee q.r q.p q.x:Int)+cut o+((fee q'.r q'.p q'.x:Int)+cut oo+m)+6
            rw [hfee'];omega
          · simp only [List.length_cons,Int.natCast_succ]
            omega

-- A station p before the deficit, at least one ordinary layer between
-- if it has only 0/1 immediate tokens, and four further positive-debt
-- cuts suffice for a strictly cheaper actual AF trace.
theorem shortage_five_improves_any
    {t atf u:State} {q f:Raw} {qs tail:List Raw} {c1 c2:Int}
    (preftrace:RawTrace t (q::qs) atf c1)
    (gf:LegalAF f.r atf f.p f.x)
    (post:RawTrace (out f.r atf f.p f.x) tail u c2)
    (station:1≤q.r.canStop) (nonterminal:q.r.terminal=false)
    (large:2*((q::qs).length:Int)+2+2*(tail.length:Int)≤stock t)
    (middle:0<qs.length)
    (short:atf.a<demand f.p)
    (pos:0<(out f.r atf f.p f.x).b)
    (positive:allDebtPositive (out f.r atf f.p f.x) tail)
    (four:4≤tail.length):
    ∃ ps w d,RawTrace t ps w d ∧
      ps.map Raw.r=(q::qs++[f]++tail).map Raw.r ∧
      Valid w ∧ Dom w u ∧
      d<c1+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+c2 := by
  have hshort:atf.a<2:=by have :=gf.bit;unfold demand at short;omega
  have hnopark:=no_park_before_shortage preftrace (by omega) hshort
  have hbefore:=trace_a_lower preftrace
  have hl:1≤t.l:=by unfold stock at large;omega
  obtain ⟨ps,w,d,hp,hm,hv,hd,hc,ha⟩:=forced_prefix_any preftrace
    (hnopark q (by simp)) station nonterminal hl (by omega)
    (.inl middle) (fun q h=>hnopark q (List.mem_cons_of_mem _ h))
  let fnew:Raw:=⟨f.r,f.p,demand f.p⟩
  let n:=out f.r w fnew.p fnew.x
  have hbit:=gf.bit
  have huse:=gf.available
  have hdem:demand f.p≤w.a:=by unfold demand;omega
  have hdef:=deficit_step gf hv hdem hd (by omega) pos
  have hleg:LegalAF f.r w fnew.p fnew.x:=hdef.1
  have hdom:Dom n (out f.r atf f.p f.x):=hdef.2.1
  have hlt:n.b<(out f.r atf f.p f.x).b:=hdef.2.2.1
  have hn:Valid n:=out_valid hleg
  have hna:w.a-2≤n.a:=(step_a_lower f.r w fnew.p fnew.x hleg).1
  obtain ⟨pts,w',d',hr,hm',hv',hd',hc',ha'⟩:=strict_copy_trace post n hn hdom hlt (by omega) positive
  have hh:RawTrace w (fnew::pts) w' ((fee f.r fnew.p fnew.x:Int)+cut n+d'):=RawTrace.cons hleg hr
  have htrace:=rawTrace_append hp hh
  refine ⟨ps++fnew::pts,w',_,htrace,?_,hv',hd',?_⟩
  · simp only [List.map_append,List.map_cons,hm,hm',fnew]
    simp [List.append_assoc]
  · have hfc:=hdef.2.2.2.2
    change (fee f.r fnew.p fnew.x:Int)+cut n≤(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x) at hfc
    omega


theorem shortage_five_not_optimal_any
    {t atf u:State} {q f:Raw} {qs tail:List Raw} {c1 c2 c3:Int} {rest:List Layer}
    (preftrace:RawTrace t (q::qs) atf c1)
    (gf:LegalAF f.r atf f.p f.x)
    (post:RawTrace (out f.r atf f.p f.x) tail u c2)
    (tailrun:Run u rest c3)
    (station:1≤q.r.canStop) (nonterminal:q.r.terminal=false)
    (large:2*((q::qs).length:Int)+2+2*(tail.length:Int)≤stock t)
    (middle:0<qs.length)
    (short:atf.a<demand f.p)
    (pos:0<(out f.r atf f.p f.x).b)
    (positive:allDebtPositive (out f.r atf f.p f.x) tail)
    (four:4≤tail.length):
    ¬OptimalFrom t ((q::qs++[f]++tail).map Raw.r++rest)
      (c1+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+c2+c3) := by
  intro opt
  obtain ⟨ps,w,d,hp,hm,hv,dom,hd⟩:=shortage_five_improves_any preftrace gf post station nonterminal large middle short pos positive four
  obtain ⟨k,hk,g⟩:=greedy_complete tailrun hv dom
  have hrun:=rawTrace_append_run hp (greedy_sound g)
  rw [hm] at hrun
  have ho:=opt _ hrun
  omega

-- The local large-stock hypothesis above follows from the real nine-unit
-- weight threshold. We take the earliest station p; it is not necessary
-- to search for the last prior station with two immediately available
-- tokens. The low-a branch explicitly repairs debt at the next layer.
theorem high_window_shortage_not_optimal_any
    {t atf u highState:State} {q f:Raw} {qs tail before after:List Raw}
    {c1 c2 c3 c0:Int} {rest:List Layer}
    (preftrace:RawTrace t (q::qs) atf c1)
    (hightrace:RawTrace t before highState c0)
    (before_split:q::qs=before++after)
    (S:Nat) (hW:weight (q::qs)≤S) (hK:8*(1+(S:Int))<stock highState)
    (gf:LegalAF f.r atf f.p f.x)
    (post:RawTrace (out f.r atf f.p f.x) tail u c2)
    (tailrun:Run u rest c3)
    (station:1≤q.r.canStop) (nonterminal:q.r.terminal=false)
    (middle:0<qs.length)
    (short:atf.a<demand f.p)
    (pos:0<(out f.r atf f.p f.x).b)
    (positive:allDebtPositive (out f.r atf f.p f.x) tail)
    (four:tail.length=4):
    ¬OptimalFrom t ((q::qs++[f]++tail).map Raw.r++rest)
      (c1+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+c2+c3) := by
  have hwapp:∀ xs ys, weight (xs++ys)=weight xs+weight ys:=by
    intro xs ys
    induction xs with
    | nil=>simp [weight]
    | cons x xs ih=>simp only [List.cons_append,weight,ih];omega
  have hwb:weight before≤S:=by rw [before_split,hwapp] at hW;omega
  have hlarge:=high_earlier hightrace S hwb hK
  have hlen:=weight_ge_length (q::qs)
  have hpos:0<S:=by simp only [List.length_cons] at hlen;omega
  have large:2*((q::qs).length:Int)+2+2*(tail.length:Int)≤stock t:=by omega
  exact shortage_five_not_optimal_any preftrace gf post tailrun station nonterminal large middle short pos positive (by omega)


#print axioms forced_prefix_any
#print axioms shortage_five_improves_any
#print axioms high_window_shortage_not_optimal_any
theorem high_window_zero_in_five_any
    {t atf endpoint highState:State} {q f:Raw} {qs afterf before after:List Raw}
    {c1 c2 c0:Int}
    (preftrace:RawTrace t (q::qs) atf c1)
    (hightrace:RawTrace t before highState c0)
    (before_split:q::qs=before++after)
    (S:Nat) (hW:weight (q::qs)≤S) (hK:8*(1+(S:Int))<stock highState)
    (gf:LegalAF f.r atf f.p f.x)
    (post:RawTrace (out f.r atf f.p f.x) afterf endpoint c2) (finish:Finished endpoint)
    (opt:OptimalFrom t ((q::qs++f::afterf).map Raw.r)
      (c1+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+c2))
    (station:1≤q.r.canStop) (nonterminal:q.r.terminal=false)
    (middle:0<qs.length) (short:atf.a<demand f.p):
    0∈debtOutputs atf (f::afterf.take 4) := by
  have hwb:weight before≤S:=by rw [before_split,weight_append] at hW;omega
  have hlarge:=high_earlier hightrace S hwb hK
  have hlen:=weight_ge_length (q::qs)
  have hpref:stock t-2*((q::qs).length:Int)≤stock atf:=(trace_stock_bounds preftrace).1
  have hf:stock atf-2≤stock (out f.r atf f.p f.x):=(step_stock_bounds f.r atf f.p f.x gf).1
  have hpost:stock (out f.r atf f.p f.x)-2*(afterf.length:Int)≤stock endpoint:=(trace_stock_bounds post).1
  have hzero:stock endpoint=0:=by obtain ⟨ha,hl,_⟩:=finish;unfold stock;omega
  have hfour:4≤afterf.length:=by omega
  let front:=afterf.take 4
  let back:=afterf.drop 4
  have hsplit:front++back=afterf:=List.take_append_drop _ _
  have hlen4:front.length=4:=by simp [front,List.length_take,Nat.min_eq_left hfour]
  rw [←hsplit] at post
  obtain ⟨mid,a,b,hftrace,hbtrace,hcost⟩:=AFSelection.Actual.raw_split post
  have tailrun:=AFSelection.Actual.raw_to_run hbtrace finish
  by_cases hmem:0∈debtOutputs atf (f::front)
  · exact hmem
  · have htrace:RawTrace atf (f::front) mid ((fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+a):=.cons gf hftrace
    have hpos:allDebtPositive atf (f::front):=(positive_iff_nozero htrace).mpr hmem
    have hh:=high_window_shortage_not_optimal_any preftrace hightrace before_split S hW hK gf hftrace tailrun station nonterminal middle short hpos.1 hpos.2 hlen4
    apply False.elim
    apply hh
    have hl:(q::qs++[f]++front).map Raw.r++back.map Raw.r=(q::qs++f::afterf).map Raw.r:=by
      rw [←List.map_append]
      congr 1
      simp only [List.cons_append,List.singleton_append,List.append_assoc]
      rw [←hsplit]
      simp [List.append_assoc]
    rw [hl]
    have ht:c1+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+a+b=
        c1+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+c2:=by omega
    rw [ht]
    exact opt


#print axioms high_window_zero_in_five_any
end AFShort
