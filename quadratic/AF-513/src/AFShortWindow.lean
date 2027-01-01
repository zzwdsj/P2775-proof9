import AFShortDebt
namespace AFShort
open P2775Temporal.Scan
open P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
def debtOutputs (t:State):List Raw→List Int
  | []=>[]
  | q::qs=>let u:=out q.r t q.p q.x
    u.b::debtOutputs u qs

theorem debt_outputs_positive (t:State) (qs:List Raw):
    allDebtPositive t qs ↔ ∀ b∈debtOutputs t qs,0<b := by
  induction qs generalizing t with
  | nil=>simp [allDebtPositive,debtOutputs]
  | cons q qs ih=>
    simp only [allDebtPositive,debtOutputs,List.mem_cons]
    rw [ih]
    constructor
    · intro h b hb
      rcases hb with rfl|hb
      · exact h.1
      · exact h.2 b hb
    · intro h
      exact ⟨h _ (.inl rfl),fun b hb=>h b (.inr hb)⟩

theorem debt_outputs_nonneg {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c):
    ∀ b∈debtOutputs t qs,0≤b := by
  induction h with
  | nil=>simp [debtOutputs]
  | @cons t q qs u n g h ih=>
    intro b hb
    simp only [debtOutputs,List.mem_cons] at hb
    rcases hb with rfl|hb
    · exact (out_valid g).2.2
    · exact ih b hb

theorem positive_iff_nozero {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c):
    allDebtPositive t qs ↔ 0∉debtOutputs t qs := by
  rw [debt_outputs_positive]
  constructor
  · intro hp hn
    have hh:=hp 0 hn
    omega
  · intro hn b hb
    have h0:=debt_outputs_nonneg h b hb
    by_cases h1:b=0
    · subst b;contradiction
    · omega

theorem weight_append (xs ys:List Raw):weight (xs++ys)=weight xs+weight ys := by
  induction xs with
  | nil=>simp [weight]
  | cons x xs ih=>simp only [List.cons_append,weight,ih];omega

-- A shortage in the high-stock unit of an optimal actual run necessarily
-- reaches debt zero within the first five outgoing cuts, including the
-- shortage's own cut. The <5 available cuts case is impossible by the
-- inventory bound and the original Finished condition.
theorem high_window_zero_in_five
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
    (greedy:q.x=P2775Temporal.AFBridge.greedy q.r t q.p)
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
    have hh:=high_window_shortage_not_optimal preftrace hightrace before_split S hW hK gf hftrace tailrun station nonterminal greedy middle short hpos.1 hpos.2 hlen4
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

-- For greedy picks, positive debt cannot grow when the input has enough
-- immediately available stock. Even its one direct-side discount cannot
-- make debt grow: that exception guarantees at least one side supplier.
theorem greedy_debt_growth_short {r:Layer} {t:State} {p:Pick}
    (g:LegalAF r t p (P2775Temporal.AFBridge.greedy r t p))
    (grow:t.b<(out r t p (P2775Temporal.AFBridge.greedy r t p)).b):
    t.a<demand p := by
  by_cases ha:demand p≤t.a
  · have hb:=g.valid.2.2
    unfold demand at ha
    unfold out P2775Temporal.AFBridge.out balance P2775Temporal.AFBridge.greedy at grow
    split at grow
    · rename_i h
      obtain ⟨hstop,hm,hlt⟩:=h
      rw [show min t.a (1+(p.stop:Int)-1)=1+(p.stop:Int)-1 by omega] at grow
      have hC:1≤(r.realHole.toNat:Int)+p.m:=by omega
      simp only at grow
      omega
    · rw [show min t.a (1+(p.stop:Int)-0)=1+(p.stop:Int) by omega] at grow
      simp only at grow
      omega
  · omega

theorem step_debt_growth_le_two {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x):
    (out r t p x).b≤t.b+2 := by
  have hb:=g.valid.2.2
  have hx:=g.nonneg
  have hs:=g.bit
  simp only [out,P2775Temporal.AFBridge.out,balance]
  omega

theorem trace_debt_growth_le {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c):
    u.b≤t.b+2*(qs.length:Int) := by
  induction h with
  | nil=>simp
  | @cons t q qs u n g h ih=>
    have h1:=step_debt_growth_le_two g
    change (AFSelection.Actual.out q.r t q.p q.x).b≤t.b+2 at h1
    simp only [List.length_cons,Int.natCast_succ]
    omega


theorem greedy_trace_split {t:State} {front back:List Raw} {c1:Int} {mid:State}
    (h:RawTrace t front mid c1) (hg:allGreedy t (front++back)):
    allGreedy t front ∧ allGreedy mid back := by
  induction h with
  | nil=>exact ⟨by simp [allGreedy],hg⟩
  | cons g h ih=>
    obtain ⟨ha,hb⟩:=ih hg.2
    exact ⟨⟨hg.1,ha⟩,hb⟩

theorem last_zero_split {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c)
    (zero:t.b=0∨0∈debtOutputs t qs):
    ∃ front back mid a b, qs=front++back ∧ RawTrace t front mid a ∧
      RawTrace mid back u b ∧ mid.b=0 ∧ allDebtPositive mid back ∧ c=a+b := by
  induction h with
  | nil t=>
    have hz:t.b=0:=by simpa [debtOutputs] using zero
    exact ⟨[],[],t,0,0,rfl,.nil t,.nil t,hz,by simp [allDebtPositive],by omega⟩
  | @cons t q qs u n g h ih=>
    let w:=out q.r t q.p q.x
    by_cases hz:w.b=0∨0∈debtOutputs w qs
    · obtain ⟨front,back,mid,a,b,he,hr,hb,hmid,hpos,hcost⟩:=ih hz
      exact ⟨q::front,back,mid,_,b,by simp [he],.cons g hr,hb,hmid,hpos,by omega⟩
    · have hz1:w.b≠0:=fun h=>hz (.inl h)
      have hz2:0∉debtOutputs w qs:=fun h=>hz (.inr h)
      have hpos:allDebtPositive w qs:=(positive_iff_nozero h).mpr hz2
      have ht:t.b=0:=by
        rcases zero with h|h
        · exact h
        · simp only [debtOutputs,List.mem_cons] at h
          rcases h with h|h
          · exact False.elim (hz1 h.symm)
          · exact False.elim (hz2 h)
      have hw0:0≤w.b:=(out_valid g).2.2
      have hw:0<w.b:=by omega
      exact ⟨[],q::qs,t,0,_,rfl,.nil t,.cons g h,ht,⟨hw,hpos⟩,by simp⟩

-- If a unit contains a zero debt but ends above 8, there is a real
-- shortage following its last zero and at least five positive cuts
-- within that same unit. This is precisely the forbidden pattern above.
theorem zero_then_debt_gt8_witness {t u:State} {qs:List Raw} {c:Int}
    (h:RawTrace t qs u c) (hg:allGreedy t qs)
    (zero:t.b=0∨0∈debtOutputs t qs) (high:8<u.b):
    ∃ front q back mid a b,qs=front++q::back ∧
      RawTrace t front mid a ∧ mid.b=0 ∧
      LegalAF q.r mid q.p q.x ∧ q.x=P2775Temporal.AFBridge.greedy q.r mid q.p ∧
      mid.a<demand q.p ∧ RawTrace (out q.r mid q.p q.x) back u b ∧
      4≤back.length ∧ allDebtPositive mid (q::back) ∧
      c=a+(fee q.r q.p q.x:Int)+cut (out q.r mid q.p q.x)+b := by
  obtain ⟨front,back,mid,a,b,he,hf,hb,hmid,hpos,hcost⟩:=last_zero_split h zero
  have hlen:=trace_debt_growth_le hb
  have hl:5≤back.length:=by omega
  have hg':allGreedy mid back:=(greedy_trace_split hf (by rwa [←he])).2
  cases back with
  | nil=>simp at hl
  | cons q back=>
    cases hb with
    | @cons _ _ _ _ b g tail=>
      have hq:=hg'.1
      have hpos':0<(out q.r mid q.p q.x).b:=hpos.1
      have hshort:mid.a<demand q.p:=greedy_debt_growth_short (by rwa [←hq]) (by rw [←hq,hmid];exact hpos')
      refine ⟨front,q,back,mid,a,b,he,hf,hmid,g,hq,hshort,tail,?_,hpos,by change c=a+(fee q.r q.p q.x:Int)+AFSelection.Actual.cut (AFSelection.Actual.out q.r mid q.p q.x)+b;omega⟩
      simp only [List.length_cons] at hl
      omega

theorem debt_rise_exists {t u:State} {qs:List Raw} {c:Int}
    (h:RawTrace t qs u c) (hg:allGreedy t qs) (rise:t.b<u.b):
    ∃ front q back mid a b,qs=front++q::back ∧
      RawTrace t front mid a ∧ LegalAF q.r mid q.p q.x ∧
      q.x=P2775Temporal.AFBridge.greedy q.r mid q.p ∧ mid.a<demand q.p ∧
      mid.b<(out q.r mid q.p q.x).b ∧
      RawTrace (out q.r mid q.p q.x) back u b ∧ c=a+(fee q.r q.p q.x:Int)+cut (out q.r mid q.p q.x)+b := by
  induction h with
  | nil=>omega
  | @cons t q qs u n g h ih=>
    let w:=out q.r t q.p q.x
    by_cases hr:t.b<w.b
    · have hg1:=hg.1
      have hshort:t.a<demand q.p:=greedy_debt_growth_short (by rwa [←hg1]) (by rwa [←hg1])
      exact ⟨[],q,qs,t,0,n,rfl,.nil t,g,hg1,hshort,hr,h,by simp [AFSelection.Actual.cut,AFSelection.Actual.out,cut,out]⟩
    · have hww:(AFSelection.Actual.out q.r t q.p q.x).b<u.b:=by change w.b<u.b;omega
      obtain ⟨front,q',back,mid,a,b,he,hf,g',hg',hshort,hr',hb,hcost⟩:=ih hg.2 hww
      exact ⟨q::front,q',back,mid,_,b,by simp [he],.cons g hf,g',hg',hshort,hr',hb,by omega⟩

end AFShort

#print axioms AFShort.debt_outputs_positive
#print axioms AFShort.debt_outputs_nonneg
#print axioms AFShort.positive_iff_nozero
#print axioms AFShort.weight_append
#print axioms AFShort.high_window_zero_in_five
#print axioms AFShort.greedy_debt_growth_short
#print axioms AFShort.step_debt_growth_le_two
#print axioms AFShort.trace_debt_growth_le
#print axioms AFShort.greedy_trace_split
#print axioms AFShort.last_zero_split
#print axioms AFShort.zero_then_debt_gt8_witness
#print axioms AFShort.debt_rise_exists

