import AFGlobalSaturation
namespace AFUnit
open P2775Temporal P2775Tree P2775Staged P2775Concrete
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFShort (stock)
abbrev weight:=AFShort.weight

-- Each source-level Unit occupies its station and all intervening
-- nonstation nonterminal rows, exactly [pos,nextPos).
structure Unit where
  station:Raw
  corridor:List Raw
def Unit.rows (u:Unit):List Raw:=u.station::u.corridor
def Unit.w (u:Unit):Nat:=u.rows.length+u.station.r.side.length
def Unit.real (u:Unit):Prop:=u.station.r.canStop=1 ∧
  u.station.r.terminal=false ∧ ∀ q∈u.corridor,q.r.canStop=0∧q.r.terminal=false∧q.r.side=[]

theorem ordinary_row_no_side {T:RootedTree} {s i:Nat} {A:Holes}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (hs:(row T s A i).canStop=0) (ht:(row T s A i).terminal=false):
    (row T s A i).side=[] := by
  have hi:i≠T.dep s:=by simpa [row] using ht
  have hbranch:¬(i<T.dep s ∧ 0<branchCount T s i):=by
    intro h
    simp [row,h] at hs
  change (sideHoles T s A i).map (radial T s)=[]
  rw [List.map_eq_nil_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨hh,hl,hn⟩:=(side_index va s i).mem x |>.mp hx
  have hbc:0<branchCount T s i:=by
    rw [branchCount,List.countP_pos_iff]
    exact ⟨x,va _ hh,decide_eq_true ⟨hl,hn⟩⟩
  have hcap:=level_cap vs x
  omega

theorem actual_plain_no_side {T:RootedTree} {s:Nat} {A:Holes} {r:Layer}
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (hm:r∈rows T s A) (hs:r.canStop=0) (ht:r.terminal=false):r.side=[] := by
  obtain ⟨i,hi,hcap,he⟩:=row_mem.mp hm
  subst r
  exact ordinary_row_no_side vs va hs ht

theorem plain_weight (qs:List Raw) (h:∀ q∈qs,q.r.side=[]):weight qs=qs.length := by
  induction qs with
  | nil=>rfl
  | cons q qs ih=>
    have hs:=h q (by simp)
    have ht:=ih (fun q hm=>h q (by simp [hm]))
    simp [weight,AFShort.weight,AFShort.localWeight,hs,ht]
    omega

theorem unit_weight (u:Unit) (h:u.real):weight u.rows=u.w := by
  have hh:∀ q∈u.corridor,q.r.side=[]:=fun q hq=>(h.2.2 q hq).2.2
  have hlen:=plain_weight u.corridor hh
  simp [Unit.rows,Unit.w,weight,AFShort.weight,AFShort.localWeight,hlen]
  omega

def allRows (us:List Unit):List Raw:=(us.map Unit.rows).flatten
def allWeight (us:List Unit):Nat:=(us.map Unit.w).sum

theorem all_weight (us:List Unit) (h:∀ u∈us,u.real):weight (allRows us)=allWeight us := by
  induction us with
  | nil=>rfl
  | cons u us ih=>
    have hu:=unit_weight u (h u (by simp))
    have ht:=ih (fun v hv=>h v (by simp [hv]))
    change weight (u.rows++allRows us)=u.w+allWeight us
    change AFShort.weight (u.rows++allRows us)=u.w+allWeight us
    rw [AFGlobal.weight_append]
    change weight u.rows+weight (allRows us)=_
    rw [hu,ht]

theorem units_len (us:List Unit):us.length≤(allRows us).length := by
  induction us with
  | nil=>simp [allRows]
  | cons u us ih=>
    simp [allRows,Unit.rows] at *
    omega

theorem units_append (us vs:List Unit):allRows (us++vs)=allRows us++allRows vs := by
  simp [allRows,List.map_append,List.flatten_append]

theorem units_nonterminal (us:List Unit) (h:∀ u∈us,u.real):
    ∀ q∈allRows us,q.r.terminal=false := by
  induction us with
  | nil=>simp [allRows]
  | cons u us ih=>
    intro q hq
    change q∈u.rows++allRows us at hq
    rcases List.mem_append.mp hq with hq|hq
    · rcases List.mem_cons.mp hq with he|hm
      · subst q;exact (h u (by simp)).2.1
      · exact ((h u (by simp)).2.2 q hm).2.1
    · exact ih (fun v hv=>h v (by simp [hv])) q hq

-- C++ starts high only after eight actual units. Every such unit has a
-- real head, so the omitted release occurs at least eight cuts after the
-- left of the window. The nine-unit weight is exactly code's sum.
theorem nine_window_geometry (old:List Unit) (cur:Unit)
    (hn:old.length=8) (h:∀ u∈old++[cur],u.real)
    (pre post:List Raw) (q:Raw) (hs:cur.rows=pre++q::post):
    8≤(allRows old++pre).length ∧
    weight ((allRows old++pre)++q::post)=allWeight (old++[cur]) ∧
    (∀ r∈((allRows old++pre)++q::post),r.r.terminal=false) := by
  have hlen:=units_len old
  have hwhole:allRows (old++[cur])=(allRows old++pre)++q::post:=by
    rw [units_append]
    simp [allRows,hs,List.append_assoc]
  refine ⟨by simp;omega,?_,?_⟩
  · rw [←hwhole];exact all_weight _ h
  · rw [←hwhole];exact units_nonterminal _ h

-- Actual source-level threshold T=8*(1+allWeight(old++[cur])),
-- eight previous station units plus the full current one. The old/current
-- split is the exact designated high cut. No extra stock hypotheses.
theorem high_unit_saturates {T:RootedTree} {s P f:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (t:EntryState) (off:ArithmeticOffer T s A t P)
    {v w u:State} {pre before after:List Raw} {q:Raw} {a b c:Int}
    (old:List Unit) (cur:Unit) (hold:old.length=8)
    (hreal:∀ U∈old++[cur],U.real)
    (his:cur.rows=before++q::after)
    (hpre:RawTrace (P2775Temporal.AFBridge.initial t) pre v a)
    (hleft:RawTrace v (allRows old) w b)
    (hright:RawTrace w cur.rows u c)
    (high:8*(1+(allWeight (old++[cur]):Int))<stock w)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r u p x) (post:Run (P2775Temporal.AFBridge.out r u p x) rest d)
    (hc:1≤r.canStop) (hn:r.terminal=false) (hg:x=greedy r u p)
    (hrows:rows T s A=pre.map Raw.r++((allRows old++cur.rows).map Raw.r++r::rest))
    (opt:AFGlobal.PhysicalOpt T s A (P+f+T.dep s))
    (hf:a+((b+c)+(fee r p x:Int)+P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r u p x)+d)=(f:Int)):
    q.p.y=1+q.p.stop := by
  obtain ⟨hlen,hw,hnon⟩:=nine_window_geometry old cur hold hreal before after q his
  have he:allRows old++cur.rows=(allRows old++before)++q::after:=by rw [his];simp [List.append_assoc]
  have hwin:=AFShort.rawTrace_append hleft hright
  rw [he] at hwin hrows
  have hw':AFShort.weight (allRows old++cur.rows)≤allWeight (old++[cur]):=by
    rw [he];change weight ((allRows old++before)++q::after)≤_;omega
  have hlarge:=AFGlobal.high_window_survivors_at_cut hleft hright _ hw' high
  rw [he] at hlarge
  exact AFGlobal.global_release_saturated_with_zero vs ns va ha t off hpre hwin hlarge
    (by omega) hnon g post hc hn hg hrows opt hf

-- If the current unit ends immediately at terminal, a high stock cannot
-- reach the all-zero final state. Include terminal row in raw suffix; it
-- has length cur.rows.length+1, accounted for by the weight plus 1.
theorem high_unit_terminal_impossible {w u:State} {suffix:List Raw} {c:Int}
    (old:List Unit) (cur:Unit)
    (hs:suffix.length≤cur.rows.length+1)
    (hreal:∀ U∈old++[cur],U.real)
    (h:RawTrace w suffix u c) (finish:Finished u)
    (high:8*(1+(allWeight (old++[cur]):Int))<stock w):False := by
  have hw:=all_weight (old++[cur]) hreal
  have hlen:=AFShort.weight_ge_length (allRows (old++[cur]))
  have he:allRows (old++[cur])=allRows old++cur.rows:=by rw [units_append];simp [allRows]
  rw [he] at hlen
  change AFShort.weight (allRows (old++[cur]))=_ at hw
  rw [he] at hw
  rw [hw] at hlen
  simp at hlen
  exact AFGlobal.high_cannot_finish h finish (by omega)

-- Actual source rows determine the corridor emptiness automatically:
-- only station and nonterminal predicates are needed from unit grouping.
theorem real_from_actual {T:RootedTree} {s:Nat} {A:Holes} (u:Unit)
    (vs:T.valid s) (va:ValidHoles T.cutTree A)
    (hm:∀ q∈u.rows,q.r∈rows T s A)
    (hs:u.station.r.canStop=1) (ht:u.station.r.terminal=false)
    (hc:∀ q∈u.corridor,q.r.canStop=0∧q.r.terminal=false):u.real := by
  refine ⟨hs,ht,?_⟩
  intro q hq
  obtain ⟨h1,h2⟩:=hc q hq
  exact ⟨h1,h2,actual_plain_no_side vs va (hm q (List.mem_cons.mpr (.inr hq))) h1 h2⟩

-- Current unit's entrance lock is nonzero, using the preceding eight
-- units. High threshold uses current unit too, hence is only stronger.
theorem weight_snoc (old:List Unit) (cur:Unit):allWeight (old++[cur])=allWeight old+cur.w := by
  induction old with
  | nil=>simp [allWeight]
  | cons q qs ih=>
    change q.w+allWeight (qs++[cur])=q.w+allWeight qs+cur.w
    rw [ih]
    omega

theorem high_unit_entry_locked {T:RootedTree} {s P f:Nat} {A:Holes}
    (vs:T.valid s) (ns:s≠T.root) (va:ValidHoles T.cutTree A) (ha:A s=true)
    (t:EntryState) (off:ArithmeticOffer T s A t P)
    {v w:State} {pre:List Raw} {a b:Int}
    (old:List Unit) (cur:Unit) (hold:old.length=8)
    (hreal:∀ U∈old++[cur],U.real)
    (hpre:RawTrace (P2775Temporal.AFBridge.initial t) pre v a)
    (hleft:RawTrace v (allRows old) w b)
    (high:8*(1+(allWeight (old++[cur]):Int))<stock w)
    {r:Layer} {p:Pick} {x:Int} {rest:List Layer} {d:Int}
    (g:LegalAF r w p x) (post:Run (P2775Temporal.AFBridge.out r w p x) rest d)
    (hc:1≤r.canStop) (hn:r.terminal=false) (hg:x=greedy r w p)
    (hrows:rows T s A=pre.map Raw.r++((allRows old).map Raw.r++r::rest))
    (opt:AFGlobal.PhysicalOpt T s A (P+f+T.dep s))
    (hf:a+(b+(fee r p x:Int)+P2775Temporal.AFBridge.cut (P2775Temporal.AFBridge.out r w p x)+d)=(f:Int)):
    1≤w.l := by
  have hrealOld:∀ U∈old,U.real:=fun U hu=>hreal U (by simp [hu])
  have hlen:=units_len old
  have hw:=all_weight old hrealOld
  have he:=weight_snoc old cur
  rw [he] at high
  have hlarge:2+3*(weight (allRows old):Int)<stock w:=by rw [hw];omega
  obtain ⟨xs,q₁,q₂,he'⟩:=AFGlobal.split_last_two (allRows old) (by omega)
  have hw':RawTrace v (xs++[q₁,q₂]) w b:=by rw [←he'];exact hleft
  have hlarge':2+3*(AFShort.weight (xs++[q₁,q₂]):Int)<stock w:=by rw [←he'];exact hlarge
  have hlen':7≤(xs++[q₁,q₂]).length:=by rw [←he'];omega
  have hnon:=units_nonterminal old hrealOld
  have h1:=hnon q₁ (by rw [he'];simp)
  have h2:=hnon q₂ (by rw [he'];simp)
  rw [he'] at hrows
  exact AFGlobal.global_zero_lock vs ns va ha t off hpre hw' hlarge' hlen' h1 h2 g post hc hn hg hrows opt hf

end AFUnit
#print axioms AFUnit.ordinary_row_no_side
#print axioms AFUnit.actual_plain_no_side
#print axioms AFUnit.unit_weight
#print axioms AFUnit.all_weight
#print axioms AFUnit.units_len
#print axioms AFUnit.units_append
#print axioms AFUnit.units_nonterminal
#print axioms AFUnit.nine_window_geometry

#print axioms AFUnit.high_unit_saturates
#print axioms AFUnit.high_unit_terminal_impossible

#print axioms AFUnit.real_from_actual
#print axioms AFUnit.high_unit_entry_locked

