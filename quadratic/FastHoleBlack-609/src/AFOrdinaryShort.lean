import AFVirtualShort
import AFChainKernel
namespace AFOrdinaryShort
open P2775Temporal P2775Tree P2775Concrete P2775Staged
open P2775Temporal.Scan P2775Temporal.AFBridge
open AFSelection.Actual (Raw RawTrace)
open AFPrice AFPricePhysical AFMainLocal AFVirtualShort
abbrev Label:=P2775Temporal.AFBridge.Label
abbrev Station:=P2775Temporal.AFBridge.Station
abbrev out:=P2775Temporal.AFBridge.out
abbrev cut:=P2775Temporal.AFBridge.cut

-- Full station output compression before a corridor. Middle buckets use
-- the alternative previous-station witness, not the next-corridor step.
-- The new output dominates the original state, including debt, at no
-- greater total cost; the alternate is itself present in a boundary slot,
-- where any replacement is dominative.
theorem slot_after_dom {u v pre : Label} {r : Layer}
    (hu : Valid u.v) (hv : Valid v.v) (hk : CompKey u v) (h : Better u v)
    (hs : Station r) (step : StepLabel r pre u) :
    ∃ w, (w=u ∨ (StepLabel r pre w ∧ w.v.l≤2)) ∧
      Dom w.v v.v ∧ w.c≤v.c := by
  rcases slot_same_or_gap hu hv hk h with ⟨d,hc⟩ | ⟨hm,hm',hc⟩
  · exact ⟨u,.inl rfl,d,hc⟩
  · obtain ⟨p,lp,ev,ec⟩ := step
    rw [ev] at hm
    obtain ⟨q,lq,eb,ek,el,ef⟩ := boundary_witness lp hs hm
    let w := Label.mk (out r pre.v q (greedy r pre.v q))
      (pre.c+(fee r q (greedy r pre.v q):Int)+cut (out r pre.v q (greedy r pre.v q)))
    change (out r pre.v q (greedy r pre.v q)).l≤2 at el
    change u.c=pre.c+(fee r p (greedy r pre.v p):Int)+cut u.v at ec
    have v' := out_valid lq
    have kb : key w.v=key v.v := by
      change key (out r pre.v q (greedy r pre.v q))=key v.v
      rw [ek,←ev,hk.1]
    have bb : w.v.b=v.v.b := by
      change (out r pre.v q (greedy r pre.v q)).b=v.v.b
      rw [eb,←ev,hk.2.1]
    have d : Dom w.v v.v := by
      refine ⟨by omega,?_,?_⟩
      · change (out r pre.v q (greedy r pre.v q)).l≤v.v.l
        have l := hm'.2
        omega
      · unfold P2775Temporal.AFBridge.net
        unfold key at kb
        omega
    have d' : Dom w.v u.v := by
      have hb := hk.2.1
      have hkey := hk.1
      refine ⟨by omega,?_,?_⟩
      · change (out r pre.v q (greedy r pre.v q)).l≤u.v.l
        rw [ev]
        have l := hm.2
        omega
      · unfold P2775Temporal.AFBridge.net
        unfold key at kb hkey
        omega
    have cd := dom_cut d'
    have wc : w.c≤u.c+4 := by
      change pre.c+(fee r q (greedy r pre.v q):Int)+cut w.v≤u.c+4
      change cut w.v≤cut u.v at cd
      omega
    exact ⟨w,.inr ⟨⟨q,lq,rfl,rfl⟩,el⟩,d,by omega⟩

theorem station_dominates {before all:List Label} {r:Layer}
    (hv:∀ v∈all,Valid v.v) (hs:Station r) (hfull:FullStation before all r)
    {v:Label} (hv0:v∈all):
    ∃ u∈compress all,Dom u.v v.v ∧ u.c≤v.c:=by
  obtain ⟨u,hu,hk,hb⟩:=compress_covered hv0
  have huv:=hv u (compress_sound hu)
  obtain ⟨p,hp,hstep⟩:=hfull.1 u (compress_sound hu)
  obtain ⟨w,hw,dom,cost⟩:=slot_after_dom huv (hv v hv0) hk hb hs hstep
  rcases hw with heq|⟨hnew,hlock⟩
  · subst w;exact ⟨u,hu,dom,cost⟩
  · have hmem:=hfull.2 p hp w hnew
    obtain ⟨z,hz,hk',hb'⟩:=compress_covered hmem
    rcases slot_same_or_gap (hv z (compress_sound hz)) (hv w hmem) hk' hb' with ⟨d,fee⟩|⟨_,hmid,_⟩
    · exact ⟨z,hz,dom_trans d dom,by omega⟩
    · have hh:=hmid.2
      omega

#print axioms slot_after_dom
#print axioms station_dominates

theorem ordinary_ab_step {a b:State} {r:Layer} {p q:Pick}
    (h:AFKernelBridge.Ordinary r) (ha:a.a=b.a) (hb:a.b=b.b)
    (g:LegalAF r a p (greedy r a p)) (f:LegalAF r b q (greedy r b q)):
    (out r a p (greedy r a p)).a=(out r b q (greedy r b q)).a ∧
    (out r a p (greedy r a p)).b=(out r b q (greedy r b q)).b := by
  have hp:p.stop=0:=by have :=g.parking;have :=h.1;omega
  have hq:q.stop=0:=by have :=f.parking;have :=h.1;omega
  have hpm:p.m=0:=by have :=g.capacity;have :=h.2.1;simp_all
  have hqm:q.m=0:=by have :=f.capacity;have :=h.2.1;simp_all
  simp [out,P2775Temporal.AFBridge.out,balance,greedy,hp,hq,hpm,hqm,ha,hb]

theorem corridor_trace_ab {a b u v:State} {qs ps:List Raw} {c d:Int}
    (g:RawTrace a qs u c) (f:RawTrace b ps v d)
    (hg:AFShort.allGreedy a qs) (hf:AFShort.allGreedy b ps)
    (eq:qs.map Raw.r=ps.map Raw.r)
    (hord:∀ q∈qs,AFKernelBridge.Ordinary q.r) (ha:a.a=b.a) (hb:a.b=b.b):
    u.a=v.a∧u.b=v.b:=by
  induction g generalizing b ps d with
  | nil a=>
    cases ps with
    | nil=>cases f;exact ⟨ha,hb⟩
    | cons p ps=>simp at eq
  | @cons a q qs u n legal tail ih=>
    cases ps with
    | nil=>simp at eq
    | cons p ps=>
      have hr:q.r=p.r:=(List.cons.inj eq).1
      have he:qs.map Raw.r=ps.map Raw.r:=(List.cons.inj eq).2
      cases f with
      | @cons _ _ _ _ m lf rest=>
        have h1:q.x=greedy q.r a q.p:=hg.1
        have h2:p.x=greedy p.r b p.p:=hf.1
        have g':LegalAF q.r a q.p (greedy q.r a q.p):=by rwa [←h1]
        have f':LegalAF q.r b p.p (greedy q.r b p.p):=by rwa [hr,←h2]
        have hab:=ordinary_ab_step (hord q (by simp)) ha hb g' f'
        rw [hr,←h2] at hab
        have hab':(out q.r a q.p q.x).a=(out p.r b p.p p.x).a ∧
            (out q.r a q.p q.x).b=(out p.r b p.p p.x).b:=by rw [h1,hr];exact hab
        exact ih rest hg.2 hf.2 he (fun z hz=>hord z (by simp [hz])) hab'.1 hab'.2

#print axioms ordinary_ab_step
#print axioms corridor_trace_ab

theorem corridor_prefix_debt {a b u v:State} {qs ps:List Raw} {c d:Int}
    (g:RawTrace a qs u c) (f:RawTrace b ps v d)
    (hg:AFShort.allGreedy a qs) (hf:AFShort.allGreedy b ps)
    (eq:qs.map Raw.r=ps.map Raw.r)
    (hord:∀ q∈qs,AFKernelBridge.Ordinary q.r) (ha:a.a=b.a) (hb:a.b=b.b)
    (j:Nat):
    ∃ x y k l, RawTrace a (qs.take j) x k ∧ RawTrace b (ps.take j) y l ∧
      x.a=y.a∧x.b=y.b:=by
  have hh:RawTrace a (qs.take j++qs.drop j) u c:=by rwa [List.take_append_drop]
  have hi:RawTrace b (ps.take j++ps.drop j) v d:=by rwa [List.take_append_drop]
  obtain ⟨x,k,k',hg',_,_⟩:=AFSelection.Actual.raw_split hh
  obtain ⟨y,l,l',hf',_,_⟩:=AFSelection.Actual.raw_split hi
  have g' := hg
  have f' := hf
  rw [←List.take_append_drop j qs] at g'
  rw [←List.take_append_drop j ps] at f'
  have h1:AFShort.allGreedy a (qs.take j):=(AFShort.greedy_trace_split hg' g').1
  have h2:AFShort.allGreedy b (ps.take j):=(AFShort.greedy_trace_split hf' f').1
  have heq:(qs.take j).map Raw.r=(ps.take j).map Raw.r:=by
    rw [List.map_take,List.map_take,eq]
  have h3:∀ q∈qs.take j,AFKernelBridge.Ordinary q.r:=fun q h=>hord q (List.mem_of_mem_take h)
  exact ⟨x,y,k,l,hg',hf',(corridor_trace_ab hg' hf' h1 h2 heq h3 ha hb)⟩

#print axioms corridor_prefix_debt

-- Exact C++ ordinary filter. The current state may be kept by any of the
-- three reasons. A real zero-ending witness wholly contained in the six
-- next units certifies the third reason without an age counter.
def ordinaryKeep (k b T win:Int) (start:Bool):Prop:=
  k≤T∨start=true∨b≤32+win

theorem short_kept {t w:State} {qs:List Raw} {c:Int} {window:List Layer}
    (h:RawTrace t qs w c) (hz:w.b=0)
    (hs:AFSelection.Actual.stationTotal qs≤6) (d:Int)
    (hw:∃ rest,window=qs.map Raw.r++rest) (T:Int) (start:Bool):
    ordinaryKeep (t.a+t.l) t.b T (AFSelection.Actual.fullPriceList d window).length start:=
  .inr (.inr (debt_fits_window h hz hs d hw))

theorem zero_then_short_debt {t u:State} {qs:List Raw} {c:Int}
    (h:RawTrace t qs u c) (hz:t.b=0) (hlen:qs.length≤4):u.b≤8:=by
  have he:=AFShort.trace_debt_growth_le h
  omega

#print axioms short_kept
#print axioms zero_then_short_debt
end AFOrdinaryShort
