import AFSelection
namespace AFShort
open P2775Temporal.Scan
open P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)

abbrev out := P2775Temporal.AFBridge.out
abbrev cut := P2775Temporal.AFBridge.cut
def stock (t:State):Int:=t.a+t.l
def demand (p:Pick):Int:=1+(p.stop:Int)
def supply (r:Layer) (p:Pick):Int:=(r.realHole.toNat:Int)+p.m
def localWeight (r:Layer):Nat:=1+r.side.length
def weight : List Raw→Nat
  | []=>0
  | q::qs=>localWeight q.r+weight qs

theorem step_stock (r:Layer) (t:State) (p:Pick) (x:Int) (g:LegalAF r t p x):
    stock (out r t p x)=stock t-x+p.y+max 0 (balance r t p x) := by
  have hz:p.stop=0∨p.stop=1:=by have :=g.bit;omega
  rcases hz with hz|hz <;> simp [stock,out,P2775Temporal.AFBridge.out,hz] <;> omega

theorem step_net (r:Layer) (t:State) (p:Pick) (x:Int) (g:LegalAF r t p x):
    net (out r t p x)=net t+supply r p-demand p+p.y := by
  have h:=step_stock r t p x g
  have hh:balance r t p x=(supply r p)-(demand p)+x-t.b:=by unfold balance supply demand;omega
  change (out r t p x).a+(out r t p x).l-(out r t p x).b =
    t.a+t.l-t.b+supply r p-demand p+p.y
  have hb:(out r t p x).b=max 0 (-(balance r t p x)):=rfl
  unfold stock at h
  omega

theorem cut_net (t:State):cut t=net t+2*t.b := by unfold cut net P2775Temporal.AFBridge.cut;omega

theorem step_stock_bounds (r:Layer) (t:State) (p:Pick) (x:Int) (g:LegalAF r t p x):
    stock t-2≤stock (out r t p x) ∧
    stock (out r t p x)≤stock t+3*(localWeight r:Int) := by
  have hs:=step_stock r t p x g
  have hx:=g.use
  have hy:=g.release
  have hp:=g.bit
  have hc:=g.capacity
  have h0:=g.nonneg
  have hB:=g.valid.2.2
  have hhole:0≤(r.realHole.toNat:Int)∧(r.realHole.toNat:Int)≤1:=by cases r.realHole <;> simp
  unfold balance at hs
  unfold localWeight
  omega

theorem step_a_lower (r:Layer) (t:State) (p:Pick) (x:Int) (g:LegalAF r t p x):
    t.a-2≤(out r t p x).a ∧
      (p.stop=1→stock t-2≤(out r t p x).a) := by
  have hx:=g.use
  have hp:=g.bit
  have hl:=g.valid.2.1
  simp only [out,P2775Temporal.AFBridge.out,stock]
  by_cases hz:p.stop=1
  · simp [hz];omega
  · simp [hz];omega

theorem trace_stock_bounds {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c):
    stock t-2*(qs.length:Int)≤stock u ∧ stock u≤stock t+3*(weight qs:Int) := by
  induction h with
  | nil t=>simp [weight]
  | @cons t q qs u n g h ih=>
    have hs:=step_stock_bounds q.r t q.p q.x g
    change stock t-2≤stock (AFSelection.Actual.out q.r t q.p q.x) ∧ stock (AFSelection.Actual.out q.r t q.p q.x)≤stock t+3*(localWeight q.r:Int) at hs
    simp only [List.length_cons,Int.natCast_succ,weight,Int.natCast_add]
    omega

theorem weight_ge_length (qs:List Raw):qs.length≤weight qs := by
  induction qs with
  | nil=>simp [weight]
  | cons q qs ih=>simp [weight,localWeight];omega

theorem trace_a_lower {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c):
    t.a-2*(qs.length:Int)≤u.a := by
  induction h with
  | nil t=>simp
  | @cons t q qs u n g h ih=>
    have ha:=(step_a_lower q.r t q.p q.x g).1
    change t.a-2≤(AFSelection.Actual.out q.r t q.p q.x).a at ha
    simp only [List.length_cons,Int.natCast_succ]
    omega

theorem prior_park_a_lower {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c)
    (park:∃ q∈qs,q.p.stop=1):
    stock t-2*(qs.length:Int)≤u.a := by
  induction h with
  | nil=>simp at park
  | @cons t q qs u n g h ih=>
    obtain ⟨q',hm,hp⟩:=park
    rcases List.mem_cons.mp hm with rfl|hm
    · have ha:=(step_a_lower q'.r t q'.p q'.x g).2 hp
      have ht:=trace_a_lower h
      change stock t-2≤(AFSelection.Actual.out q'.r t q'.p q'.x).a at ha
      simp only [List.length_cons,Int.natCast_succ]
      omega
    · have ht:=ih ⟨q',hm,hp⟩
      have hs:=(step_stock_bounds q.r t q.p q.x g).1
      change stock t-2≤stock (AFSelection.Actual.out q.r t q.p q.x) at hs
      simp only [List.length_cons,Int.natCast_succ]
      omega

theorem trace_bit {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c):∀ q∈qs,q.p.stop≤1 := by
  induction h with
  | nil=>simp
  | @cons t p ps u n g h ih=>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact g.bit
    · exact ih q hm

theorem no_park_before_shortage {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c)
    (large:2*(qs.length:Int)+2≤stock t) (short:u.a<2):
    ∀ q∈qs,q.p.stop=0 := by
  intro q hq
  have hb:=trace_bit h q hq
  by_cases hz:q.p.stop=1
  · have hh:=prior_park_a_lower h ⟨q,hq,hz⟩
    omega
  · omega

-- For the actual nine-unit window, all cuts before the designated high
-- input retain ample stock; after the input the loss is at most two per
-- layer. These are endpoint statements usable through RawTrace.split.
theorem high_earlier {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c)
    (S:Nat) (hW:weight qs≤S) (hK:8*(1+(S:Int))<stock u):
    5*(S:Int)+8<stock t := by
  have hh:=(trace_stock_bounds h).2
  omega

theorem high_later {t u:State} {qs:List Raw} {c:Int} (h:RawTrace t qs u c)
    (S:Nat) (hW:weight qs≤S) (hK:8*(1+(S:Int))<stock t):
    6*(S:Int)+8<stock u := by
  have hh:=(trace_stock_bounds h).1
  have hl:=weight_ge_length qs
  omega

def forcedPick (p:Pick):Pick:={p with stop:=1,y:=p.y+1}
def forcedSpend (t:State):Int:=min t.a 2

theorem forced_legal {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:p.stop=0) (hc:1≤r.canStop) (ht:r.terminal=false):
    LegalAF r t (forcedPick p) (forcedSpend t) := by
  have ha:=g.valid.1
  have hy:=g.release
  refine ⟨g.valid,g.give,g.capacity,hc,by simp [forcedPick],?_,?_,?_,?_,?_⟩
  · intro h;rw [ht] at h;contradiction
  · unfold forcedSpend;omega
  · unfold forcedSpend;omega
  · unfold forcedSpend forcedPick;simp;omega
  · simp [forcedPick,hs] at hy ⊢;omega

theorem forced_fee {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:p.stop=0) :
    (fee r (forcedPick p) (forcedSpend t):Int)≤(fee r p x:Int)+4 := by
  have hy:=g.release
  simp [hs] at hy
  unfold fee forcedPick
  simp only [hs,Int.natCast_add,Int.natCast_mul,Nat.mul_zero,Nat.add_zero,if_false]
  simp [show p.y≠2 by omega]
  split <;> split <;> omega

-- Greedy spent min(a,1) on a non-parking layer. Forcing one parking
-- operation and one release preserves net inventory, frees all old lock,
-- increases fee by at most four, and raises cut fee by at most two
-- (the latter only when a<2).
theorem forced_step {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:p.stop=0) (hc:1≤r.canStop) (ht:r.terminal=false)
    (hx:x=greedy r t p) (hl:1≤t.l) :
    let o:=out r t p x
    let n:=out r t (forcedPick p) (forcedSpend t)
    Valid n ∧ net n=net o ∧ stock t-2≤n.a ∧ n.l≤o.l ∧
    (if 2≤t.a then n.b=o.b else n.b≤o.b+1) ∧
    (fee r (forcedPick p) (forcedSpend t):Int)≤(fee r p x:Int)+4 ∧
    cut n≤cut o+2 := by
  have gn:=forced_legal g hs hc ht
  have hn:=out_valid gn
  let o:=out r t p x
  let n:=out r t (forcedPick p) (forcedSpend t)
  have he:=step_net r t p x g
  have he':=step_net r t (forcedPick p) (forcedSpend t) gn
  have hX:x=min t.a 1:=by rw [hx];simp [greedy,hs]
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
  have hB:(if 2≤t.a then n.b=o.b else n.b≤o.b+1) := by
    by_cases h2:2≤t.a
    · have hf:forcedSpend t=2:=by unfold forcedSpend;omega
      have hx':x=1:=by rw [hX];omega
      have hh:balance r t (forcedPick p) (forcedSpend t)=balance r t p x:=by omega
      simp [h2,hb0,hb1,hh]
    · have hf:forcedSpend t=t.a:=by unfold forcedSpend;omega
      have hx':x=t.a:=by rw [hX];omega
      have hh:balance r t (forcedPick p) (forcedSpend t)=balance r t p x-1:=by omega
      simp only [h2,if_false,hb0,hb1,hh]
      omega
  have hbb:n.b≤o.b+1:=by split at hB <;> omega
  have hcn:=cut_net n
  have hco:=cut_net o
  change Valid n ∧ net n=net o ∧ stock t-2≤n.a ∧ n.l≤o.l ∧ (if 2≤t.a then n.b=o.b else n.b≤o.b+1) ∧ _ ∧ cut n≤cut o+2
  exact ⟨hn,hnet,hna,hnl,hB,forced_fee g hs,by omega⟩


theorem copy_legal {r:Layer} {old new:State} {p:Pick} {x x':Int}
    (g:LegalAF r old p x) (hn:Valid new) (hx0:0≤x') (ha:x'≤new.a) (hx:x'≤demand p):
    LegalAF r new p x':=
  ⟨hn,g.give,g.capacity,g.parking,g.bit,g.last,hx0,ha,hx,g.release⟩

theorem copy_net {r:Layer} {old new:State} {p:Pick} {x x':Int}
    (g:LegalAF r old p x) (gn:LegalAF r new p x') (hn:net new=net old):
    net (out r new p x')=net (out r old p x) := by
  have h:=step_net r old p x g
  have h':=step_net r new p x' gn
  omega

theorem copy_lock {r:Layer} {old new:State} {p:Pick} {x x':Int}
    (h:new.l≤old.l):
    (out r new p x').l≤(out r old p x).l := by
  simp only [out,P2775Temporal.AFBridge.out]
  split <;> omega

theorem copy_debt_le {r:Layer} {old new:State} {p:Pick} {x x':Int}
    (hb:new.b≤old.b) (hx:x≤x'):
    (out r new p x').b≤(out r old p x).b := by
  simp only [out,P2775Temporal.AFBridge.out,balance]
  omega

theorem copy_debt_lt {r:Layer} {old new:State} {p:Pick} {x x':Int}
    (hb:new.b≤old.b) (hx:x≤x') (hstrict:new.b<old.b∨x<x')
    (hpos:0<(out r old p x).b):
    (out r new p x').b<(out r old p x).b := by
  simp only [out,P2775Temporal.AFBridge.out,balance] at hpos ⊢
  omega

theorem copy_dom {r:Layer} {old new:State} {p:Pick} {x x':Int}
    (g:LegalAF r old p x) (gn:LegalAF r new p x') (h:Dom new old) (hx:x≤x'):
    Dom (out r new p x') (out r old p x) :=
  ⟨copy_debt_le h.1 hx,copy_lock h.2.1,copy_net g gn h.2.2⟩

theorem copy_fee {r:Layer} {p:Pick} {x x':Int} :
    (fee r p x':Int)≤(fee r p x:Int)+2 := by
  let base:Nat:=(r.side.take p.m).sum+3*p.stop+(if p.y=2 then 1 else 0)
  let d:Nat:=if p.stop=1∧p.m>0∧x<1+(p.stop:Int) then 2 else 0
  let d':Nat:=if p.stop=1∧p.m>0∧x'<1+(p.stop:Int) then 2 else 0
  have h:d≤2:=by unfold d;split <;> omega
  change ((base-d':Nat):Int)≤((base-d:Nat):Int)+2
  omega

theorem copy_fee_nopark {r:Layer} {p:Pick} {x x':Int} (h:p.stop=0):
    fee r p x'=fee r p x := by simp [fee,h]

theorem full_debt {r:Layer} {t:State} {p:Pick}:
    (out r t p (demand p)).b=max 0 (t.b-supply r p) := by
  simp only [out,P2775Temporal.AFBridge.out,balance,supply,demand]
  congr 1
  omega

theorem no_park_balance {r:Layer} {t:State} {p:Pick} {x:Int} (h:p.stop=0):
    (out r t p x).a-(out r t p x).b=t.a-t.b+supply r p-1 := by
  simp [out,P2775Temporal.AFBridge.out,balance,supply,h]
  omega

theorem forced_high_dom {r:Layer} {t:State} {p:Pick} {x:Int}
    (g:LegalAF r t p x) (hs:p.stop=0) (hc:1≤r.canStop) (ht:r.terminal=false)
    (hx:x=greedy r t p) (hl:1≤t.l) (ha:2≤t.a):
    Dom (out r t (forcedPick p) (forcedSpend t)) (out r t p x) := by
  have hh:=forced_step g hs hc ht hx hl
  simp only [ha,if_true] at hh
  exact ⟨by omega,hh.2.2.2.1,hh.2.1⟩

-- When the earliest candidate station has only 0/1 immediate tokens,
-- the extra debt of forcing a park disappears after the next ordinary
-- layer. No hypothetical earlier source identity is used.
theorem forced_low_next_dom
    {r r':Layer} {t:State} {p p':Pick} {x x':Int}
    (g:LegalAF r t p x) (g':LegalAF r' (out r t p x) p' x')
    (hs:p.stop=0) (hs':p'.stop=0) (hc:1≤r.canStop) (ht:r.terminal=false)
    (hx:x=greedy r t p) (hl:1≤t.l) (ha:t.a≤1) :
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
  have hh:=forced_step g hs hc ht hx hl
  change Valid n∧net n=net o∧stock t-2≤n.a∧n.l≤o.l∧_ at hh
  have gn':LegalAF r' n p' (demand p'):=copy_legal g' hh.1
    (by unfold demand;simp [hs']) (by unfold demand;simp [hs'];omega) (by omega)
  have hnnet:=copy_net g' gn' hh.2.1
  have hnl:=copy_lock (r:=r') (p:=p') (x:=x') (x':=demand p') hh.2.2.2.1
  have hga:=g.valid.1
  have hX:x=t.a:=by rw [hx];simp [greedy,hs];omega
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

-- One ordinary full-spend step from a dominating state costs no more.
-- At a deficit (old spend below demand) positive debt produces a
-- strictly smaller debt and saves at least two cut units.
theorem deficit_step {r:Layer} {old new:State} {p:Pick} {x:Int}
    (g:LegalAF r old p x) (hn:Valid new) (ha:demand p≤new.a)
    (h:Dom new old) (hx:x<demand p) (hpos:0<(out r old p x).b):
    let o:=out r old p x
    let n:=out r new p (demand p)
    LegalAF r new p (demand p) ∧ Dom n o ∧ n.b<o.b ∧ cut n+2≤cut o ∧
      (fee r p (demand p):Int)+cut n≤(fee r p x:Int)+cut o := by
  have gn:=copy_legal g hn (by unfold demand;omega) ha (by omega)
  have hdom:=copy_dom g gn h (by omega)
  have hlt:=copy_debt_lt h.1 (by omega) (.inr hx) hpos
  have hC1:=cut_net (out r old p x)
  have hC2:=cut_net (out r new p (demand p))
  have hnet:=hdom.2.2
  have hF:=copy_fee (r:=r) (p:=p) (x:=x) (x':=demand p)
  exact ⟨gn,hdom,hlt,by omega,by omega⟩


def allDebtPositive (t:State) : List Raw→Prop
  | []=>True
  | q::qs=>0<(out q.r t q.p q.x).b ∧ allDebtPositive (out q.r t q.p q.x) qs

theorem rawTrace_append {t u v:State} {qs ps:List Raw} {c d:Int}
    (h:RawTrace t qs u c) (g:RawTrace u ps v d):
    RawTrace t (qs++ps) v (c+d) := by
  induction h with
  | nil t=>simpa using g
  | cons h ht ih=>
    have hh:=RawTrace.cons h (ih g)
    simpa [Int.add_assoc] using hh

theorem rawTrace_append_run {t u:State} {qs:List Raw} {rs:List Layer} {c d:Int}
    (h:RawTrace t qs u c) (g:Run u rs d):
    Run t (qs.map Raw.r++rs) (c+d) := by
  induction h with
  | nil t=>simpa using g
  | cons h ht ih=>
    have hh:=P2775Temporal.AFBridge.Run.cons h (ih g)
    simpa [Int.add_assoc] using hh

theorem full_nopark_trace {old u:State} {qs:List Raw} {c:Int} (h:RawTrace old qs u c)
    (new:State) (hn:Valid new) (dom:Dom new old) (ha:2*(qs.length:Int)≤new.a)
    (nostop:∀ q∈qs,q.p.stop=0):
    ∃ ps w d,RawTrace new ps w d ∧ ps.map Raw.r=qs.map Raw.r ∧
      Valid w ∧ Dom w u ∧ d≤c ∧ new.a-2*(qs.length:Int)≤w.a := by
  induction h generalizing new with
  | nil t=>exact ⟨[],new,0,.nil new,rfl,hn,dom,by omega,by simp⟩
  | @cons old q qs u n g h ih=>
    simp only [List.length_cons,Int.natCast_succ] at ha
    have hstop:=nostop q (by simp)
    let w:=out q.r new q.p (demand q.p)
    have g':LegalAF q.r new q.p (demand q.p):=copy_legal g hn
      (by unfold demand;omega) (by have :=g.bit;unfold demand;omega) (by omega)
    have hw:Valid w:=out_valid g'
    have hdom:Dom w (out q.r old q.p q.x):=copy_dom g g' dom g.use
    have hwa:new.a-2≤w.a:=(step_a_lower q.r new q.p (demand q.p) g').1
    have hcost:cut w≤cut (out q.r old q.p q.x):=dom_cut hdom
    have hf:=copy_fee_nopark (r:=q.r) (x:=q.x) (x':=demand q.p) hstop
    obtain ⟨ps,w',d,ht,hm,hv,hd,hprice,havail⟩:=ih w hw hdom (by omega)
      (fun q hq=>nostop q (List.mem_cons_of_mem _ hq))
    refine ⟨⟨q.r,q.p,demand q.p⟩::ps,w',_,RawTrace.cons g' ht,by simp [hm],hv,hd,?_,?_⟩
    · change (fee q.r q.p (demand q.p):Int)+cut w+d≤(fee q.r q.p q.x:Int)+cut (AFSelection.Actual.out q.r old q.p q.x)+n
      change cut w≤cut (AFSelection.Actual.out q.r old q.p q.x) at hcost
      rw [←hf];omega
    · simp only [List.length_cons,Int.natCast_succ]
      omega

theorem strict_copy_trace {old u:State} {qs:List Raw} {c:Int} (h:RawTrace old qs u c)
    (new:State) (hn:Valid new) (dom:Dom new old) (hd:new.b<old.b) (ha:2*(qs.length:Int)≤new.a)
    (positive:allDebtPositive old qs):
    ∃ ps w d,RawTrace new ps w d ∧ ps.map Raw.r=qs.map Raw.r ∧
      Valid w ∧ Dom w u ∧ d+2*(qs.length:Int)≤c ∧ new.a-2*(qs.length:Int)≤w.a := by
  induction h generalizing new with
  | nil t=>exact ⟨[],new,0,.nil new,rfl,hn,dom,by simp,by simp⟩
  | @cons old q qs u n g h ih=>
    simp only [List.length_cons,Int.natCast_succ] at ha
    let w:=out q.r new q.p q.x
    have huse:=g.use
    have hbit:=g.bit
    have g':LegalAF q.r new q.p q.x:=copy_legal g hn g.nonneg (by omega) g.use
    have hw:=out_valid g'
    have hdom:Dom w (out q.r old q.p q.x):=copy_dom g g' dom (by omega)
    have hwa:new.a-2≤w.a:=(step_a_lower q.r new q.p q.x g').1
    have hpos:0<(out q.r old q.p q.x).b:=positive.1
    have hlt:w.b<(out q.r old q.p q.x).b:=copy_debt_lt dom.1 (by omega) (.inl hd) hpos
    have hcn:=cut_net w
    have hco:=cut_net (out q.r old q.p q.x)
    have hnet:=hdom.2.2
    have hcost:cut w+2≤cut (out q.r old q.p q.x):=by omega
    obtain ⟨ps,w',d,ht,hm,hv,hd',hprice,havail⟩:=
      ih w hw hdom hlt (by omega) positive.2
    refine ⟨q::ps,w',_,RawTrace.cons g' ht,by simp [hm],hv,hd',?_,?_⟩
    · change (fee q.r q.p q.x:Int)+cut w+d+2*((q::qs).length:Int)≤
        (fee q.r q.p q.x:Int)+cut (AFSelection.Actual.out q.r old q.p q.x)+n
      simp only [List.length_cons,Int.natCast_succ]
      change cut w+2≤cut (AFSelection.Actual.out q.r old q.p q.x) at hcost
      omega
    · simp only [List.length_cons,Int.natCast_succ]
      omega


theorem forced_prefix {t u:State} {q:Raw} {qs:List Raw} {c:Int}
    (h:RawTrace t (q::qs) u c)
    (hs:q.p.stop=0) (hc:1≤q.r.canStop) (ht:q.r.terminal=false)
    (hx:q.x=greedy q.r t q.p) (hl:1≤t.l)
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
    have hf:=forced_step g hs hc ht hx hl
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
    · have hd:Dom n o:=forced_high_dom g hs hc ht hx hl h2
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
          have he:=forced_low_next_dom g g' hs hz' hc ht hx hl (by omega) hL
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
theorem shortage_five_improves
    {t atf u:State} {q f:Raw} {qs tail:List Raw} {c1 c2:Int}
    (preftrace:RawTrace t (q::qs) atf c1)
    (gf:LegalAF f.r atf f.p f.x)
    (post:RawTrace (out f.r atf f.p f.x) tail u c2)
    (station:1≤q.r.canStop) (nonterminal:q.r.terminal=false)
    (greedy:q.x= P2775Temporal.AFBridge.greedy q.r t q.p)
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
  obtain ⟨ps,w,d,hp,hm,hv,hd,hc,ha⟩:=forced_prefix preftrace
    (hnopark q (by simp)) station nonterminal greedy hl (by omega)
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


def OptimalFrom (t:State) (rs:List Layer) (c:Int):Prop :=
  (∀ d,Run t rs d→c≤d)

theorem shortage_five_not_optimal
    {t atf u:State} {q f:Raw} {qs tail:List Raw} {c1 c2 c3:Int} {rest:List Layer}
    (preftrace:RawTrace t (q::qs) atf c1)
    (gf:LegalAF f.r atf f.p f.x)
    (post:RawTrace (out f.r atf f.p f.x) tail u c2)
    (tailrun:Run u rest c3)
    (station:1≤q.r.canStop) (nonterminal:q.r.terminal=false)
    (greedy:q.x=P2775Temporal.AFBridge.greedy q.r t q.p)
    (large:2*((q::qs).length:Int)+2+2*(tail.length:Int)≤stock t)
    (middle:0<qs.length)
    (short:atf.a<demand f.p)
    (pos:0<(out f.r atf f.p f.x).b)
    (positive:allDebtPositive (out f.r atf f.p f.x) tail)
    (four:4≤tail.length):
    ¬OptimalFrom t ((q::qs++[f]++tail).map Raw.r++rest)
      (c1+(fee f.r f.p f.x:Int)+cut (out f.r atf f.p f.x)+c2+c3) := by
  intro opt
  obtain ⟨ps,w,d,hp,hm,hv,dom,hd⟩:=shortage_five_improves preftrace gf post station nonterminal greedy large middle short pos positive four
  obtain ⟨k,hk,g⟩:=greedy_complete tailrun hv dom
  have hrun:=rawTrace_append_run hp (greedy_sound g)
  rw [hm] at hrun
  have ho:=opt _ hrun
  omega

-- The local large-stock hypothesis above follows from the real nine-unit
-- weight threshold. We take the earliest station p; it is not necessary
-- to search for the last prior station with two immediately available
-- tokens. The low-a branch explicitly repairs debt at the next layer.
theorem high_window_shortage_not_optimal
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
    (greedy:q.x=P2775Temporal.AFBridge.greedy q.r t q.p)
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
  exact shortage_five_not_optimal preftrace gf post tailrun station nonterminal greedy large middle short pos positive (by omega)

def allGreedy (t:State) : List Raw→Prop
  | []=>True
  | q::qs=>q.x=P2775Temporal.AFBridge.greedy q.r t q.p ∧ allGreedy (out q.r t q.p q.x) qs

theorem raw_greedy_witness {t:State} {rs:List Layer} {c:Int}
    (h:GreedyRun t rs c):
    ∃ qs u,qs.map Raw.r=rs ∧ RawTrace t qs u c ∧ allGreedy t qs ∧ Finished u := by
  induction h with
  | @nil t h=>exact ⟨[],t,rfl,.nil t,by simp [allGreedy],h⟩
  | @cons t r p rs n g h ih=>
    obtain ⟨qs,u,hm,ht,hg,hf⟩:=ih
    exact ⟨⟨r,p,P2775Temporal.AFBridge.greedy r t p⟩::qs,u,by simp [hm],
      .cons g ht,⟨rfl,hg⟩,hf⟩

-- Exact cut-charge difference on any original optimal prefix replacement.
-- This is the splice rule used by subsequent saturation proofs.
theorem suffix_optimal {t u:State} {ps:List Raw} {rs:List Layer} {a c:Int}
    (prefixRun:RawTrace t ps u a) (opt:OptimalFrom t (ps.map Raw.r++rs) (a+c)):
    OptimalFrom u rs c := by
  intro d h
  have hr:=rawTrace_append_run prefixRun h
  have ho:=opt _ hr
  omega

end AFShort

#print axioms AFShort.step_stock
#print axioms AFShort.step_net
#print axioms AFShort.cut_net
#print axioms AFShort.step_stock_bounds
#print axioms AFShort.step_a_lower
#print axioms AFShort.trace_stock_bounds
#print axioms AFShort.weight_ge_length
#print axioms AFShort.trace_a_lower
#print axioms AFShort.prior_park_a_lower
#print axioms AFShort.trace_bit
#print axioms AFShort.no_park_before_shortage
#print axioms AFShort.high_earlier
#print axioms AFShort.high_later
#print axioms AFShort.forced_legal
#print axioms AFShort.forced_fee
#print axioms AFShort.forced_step
#print axioms AFShort.copy_legal
#print axioms AFShort.copy_net
#print axioms AFShort.copy_lock
#print axioms AFShort.copy_debt_le
#print axioms AFShort.copy_debt_lt
#print axioms AFShort.copy_dom
#print axioms AFShort.copy_fee
#print axioms AFShort.copy_fee_nopark
#print axioms AFShort.full_debt
#print axioms AFShort.no_park_balance
#print axioms AFShort.forced_high_dom
#print axioms AFShort.forced_low_next_dom
#print axioms AFShort.deficit_step
#print axioms AFShort.rawTrace_append
#print axioms AFShort.rawTrace_append_run
#print axioms AFShort.full_nopark_trace
#print axioms AFShort.strict_copy_trace
#print axioms AFShort.forced_prefix
#print axioms AFShort.shortage_five_improves
#print axioms AFShort.shortage_five_not_optimal
#print axioms AFShort.high_window_shortage_not_optimal
#print axioms AFShort.raw_greedy_witness
#print axioms AFShort.suffix_optimal
